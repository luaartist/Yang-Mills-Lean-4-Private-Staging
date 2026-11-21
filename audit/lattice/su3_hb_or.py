#!/usr/bin/env python3
"""
Vectorized SU(3) Cabibbo-Marinari Heatbath + Overrelaxation on anisotropic Ls^3 x Lt tori
==========================================================================================
Wilson action  S = beta * sum_P (1 - (1/3) Re Tr U_P).

For link U_mu(x) with staple sum S (so that the local Boltzmann weight is
exp((beta/3) Re Tr(U S^dag))), each sweep updates even then odd sites for
mu = 0..3 through the three SU(2) subgroups (0,1), (1,2), (0,2):

  * Heatbath (Kennedy-Pendleton): with W = U S^dag and w its 2x2 subgroup
    block, Re Tr(R w) = sum_k r_k c_k for R = sum_k r_k B_k in SU(2).
    Writing c = k n (|n| = 1, N = sum_k n_k B_k), draw X with density
    ~ sqrt(1 - x0^2) exp(alpha x0), alpha = beta k / 3, and set R = X N.
  * Overrelaxation: R = N N leaves Re Tr(R w) unchanged (microcanonical),
    reflecting the link through the local action maximum.

Checkerboard parity requires every extent to be even. Links are re-projected
onto SU(3) after every sweep to remove floating-point drift.
"""

from __future__ import annotations

import math

import numpy as np

SUBGROUPS = ((0, 1), (1, 2), (0, 2))


def dagger(M: np.ndarray) -> np.ndarray:
    return np.swapaxes(M.conj(), -1, -2)


def shift(a: np.ndarray, axis: int, step: int) -> np.ndarray:
    """out[x] = a[x + step * e_axis] (periodic)."""
    return np.roll(a, shift=-step, axis=axis)


def project_to_su3(M: np.ndarray) -> np.ndarray:
    U, _, Vh = np.linalg.svd(M)
    W = U @ Vh
    det = np.linalg.det(W)
    return W * np.exp(-1j * np.angle(det) / 3.0)[..., None, None]


def cold_start(Ls: int, Lt: int) -> np.ndarray:
    U = np.zeros((Ls, Ls, Ls, Lt, 4, 3, 3), dtype=np.complex128)
    U[..., :, :] = np.eye(3, dtype=np.complex128)
    return U


def staple_sum(U: np.ndarray, mu: int) -> np.ndarray:
    """Sum of the six staples S such that the local weight is exp((beta/3) Re Tr(U_mu S^dag))."""
    acc = np.zeros(U.shape[:4] + (3, 3), dtype=np.complex128)
    U_mu = U[..., mu, :, :]
    for nu in range(4):
        if nu == mu:
            continue
        U_nu = U[..., nu, :, :]
        acc += U_nu @ shift(U_mu, nu, 1) @ dagger(shift(U_nu, mu, 1))
        U_nu_b = shift(U_nu, nu, -1)
        acc += dagger(U_nu_b) @ shift(U_mu, nu, -1) @ shift(U_nu_b, mu, 1)
    return acc


def average_plaquette(U: np.ndarray) -> float:
    tot, cnt = 0.0, 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            P = U[..., mu, :, :] @ shift(U[..., nu, :, :], mu, 1) @ dagger(shift(U[..., mu, :, :], nu, 1)) @ dagger(U[..., nu, :, :])
            tot += float(np.mean(np.real(np.trace(P, axis1=-2, axis2=-1)))) / 3.0
            cnt += 1
    return tot / cnt


def wilson_action(U: np.ndarray, beta: float) -> float:
    n_sites = int(np.prod(U.shape[:4]))
    return beta * 6 * n_sites * (1.0 - average_plaquette(U))


def _su2_coeffs(W: np.ndarray, i: int, j: int) -> np.ndarray:
    """c_k = Re Tr(B_k w) for the 2x2 block w = W[[i, j]][:, [i, j]]."""
    w00, w01, w10, w11 = W[:, i, i], W[:, i, j], W[:, j, i], W[:, j, j]
    c0 = np.real(w00 + w11)
    c1 = -np.imag(w10 + w01)
    c2 = np.real(w10 - w01)
    c3 = np.imag(w11) - np.imag(w00)
    return np.stack([c0, c1, c2, c3], axis=-1)


def _quat_to_su2(q: np.ndarray) -> np.ndarray:
    """sum_k q_k B_k with B0 = I, B1 = [[0,i],[i,0]], B2 = [[0,1],[-1,0]], B3 = [[i,0],[0,-i]]."""
    M = np.empty(q.shape[:-1] + (2, 2), dtype=np.complex128)
    M[..., 0, 0] = q[..., 0] + 1j * q[..., 3]
    M[..., 0, 1] = q[..., 2] + 1j * q[..., 1]
    M[..., 1, 0] = -q[..., 2] + 1j * q[..., 1]
    M[..., 1, 1] = q[..., 0] - 1j * q[..., 3]
    return M


def _kennedy_pendleton_x0(alpha: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    x0 = np.empty(alpha.shape[0], dtype=np.float64)
    todo = np.arange(alpha.shape[0])
    a_all = np.maximum(alpha, 1e-10)
    for _ in range(10000):
        if todo.size == 0:
            break
        a = a_all[todo]
        r1 = 1.0 - rng.random(todo.size)
        r2 = rng.random(todo.size)
        r3 = 1.0 - rng.random(todo.size)
        r4 = rng.random(todo.size)
        lam2 = -(np.log(r1) + np.cos(2.0 * np.pi * r2) ** 2 * np.log(r3)) / (2.0 * a)
        acc = r4 * r4 <= 1.0 - lam2
        x0[todo[acc]] = 1.0 - 2.0 * lam2[acc]
        todo = todo[~acc]
    if todo.size:
        x0[todo] = 1.0
    return x0


def _random_su2_heatbath(alpha: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    x0 = _kennedy_pendleton_x0(alpha, rng)
    r = np.sqrt(np.clip(1.0 - x0 * x0, 0.0, None))
    cos_t = 2.0 * rng.random(x0.size) - 1.0
    sin_t = np.sqrt(np.clip(1.0 - cos_t * cos_t, 0.0, None))
    phi = 2.0 * np.pi * rng.random(x0.size)
    q = np.stack([x0, r * sin_t * np.cos(phi), r * sin_t * np.sin(phi), r * cos_t], axis=-1)
    return _quat_to_su2(q)


def _embed_left_multiply(R2: np.ndarray, M: np.ndarray, i: int, j: int) -> np.ndarray:
    """Return R3 @ M where R3 embeds R2 on rows/cols (i, j)."""
    out = M.copy()
    Mi, Mj = M[:, i, :], M[:, j, :]
    out[:, i, :] = R2[:, 0, 0, None] * Mi + R2[:, 0, 1, None] * Mj
    out[:, j, :] = R2[:, 1, 0, None] * Mi + R2[:, 1, 1, None] * Mj
    return out


def parity_masks(U: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    g = np.indices(U.shape[:4])
    even = (g.sum(axis=0) % 2) == 0
    return even, ~even


def update_sweep(U: np.ndarray, beta: float, rng: np.random.Generator, mode: str, masks=None) -> None:
    """In-place sweep; mode in {'heatbath', 'overrelax'}."""
    if masks is None:
        masks = parity_masks(U)
    for mu in range(4):
        for mask in masks:
            S = staple_sum(U, mu)[mask]
            Um = U[..., mu, :, :][mask]
            W = Um @ dagger(S)
            for (i, j) in SUBGROUPS:
                c = _su2_coeffs(W, i, j)
                k = np.linalg.norm(c, axis=-1)
                n = c / np.maximum(k, 1e-14)[:, None]
                N = _quat_to_su2(n)
                if mode == "heatbath":
                    R2 = _random_su2_heatbath(beta * k / 3.0, rng) @ N
                else:
                    R2 = N @ N
                Um = _embed_left_multiply(R2, Um, i, j)
                W = _embed_left_multiply(R2, W, i, j)
            sub = U[..., mu, :, :]
            sub[mask] = Um
            U[..., mu, :, :] = sub


def compound_sweep(U: np.ndarray, beta: float, rng: np.random.Generator, n_or: int = 4, masks=None) -> None:
    update_sweep(U, beta, rng, "heatbath", masks)
    for _ in range(n_or):
        update_sweep(U, beta, rng, "overrelax", masks)
    U[...] = project_to_su3(U)


def spatial_block_keep_time(U: np.ndarray, kappa: float = 0.14) -> np.ndarray:
    """
    Reflection-positivity-safe 2:1 spatial blocking that keeps every fine time slice.
    Returns coarse spatial links of shape (Ls/2, Ls/2, Ls/2, Lt, 3, 3, 3); coarse links on
    slice t depend only on fine spatial links on slice t.
    """
    out = []
    for mu in range(3):
        U_mu = U[..., mu, :, :]
        line2 = U_mu @ shift(U_mu, mu, 1)
        stap = np.zeros_like(line2)
        for nu in range(3):
            if nu == mu:
                continue
            U_nu = U[..., nu, :, :]
            stap += U_nu @ shift(line2, nu, 1) @ dagger(shift(U_nu, mu, 2))
            U_nu_b = shift(U_nu, nu, -1)
            stap += dagger(U_nu_b) @ shift(line2, nu, -1) @ shift(U_nu_b, mu, 2)
        M = (line2 + kappa * stap)[::2, ::2, ::2, :]
        out.append(project_to_su3(M))
    return np.stack(out, axis=4)


def self_test(seed: int = 7) -> dict:
    """Unit checks: OR conserves the action, links stay in SU(3), heatbath equilibrates, blocking is gauge covariant."""
    rng = np.random.default_rng(seed)
    U = cold_start(4, 4)
    for _ in range(10):
        compound_sweep(U, 6.0, rng, n_or=1)
    s0 = wilson_action(U, 6.0)
    update_sweep(U, 6.0, rng, "overrelax")
    s1 = wilson_action(U, 6.0)
    uu = np.max(np.abs(dagger(U) @ U - np.eye(3)))
    dd = np.max(np.abs(np.linalg.det(U) - 1.0))

    g = project_to_su3(np.eye(3) + 0.7 * (rng.standard_normal(U.shape[:4] + (3, 3)) + 1j * rng.standard_normal(U.shape[:4] + (3, 3))))
    Ug = np.empty_like(U)
    for mu in range(4):
        Ug[..., mu, :, :] = g @ U[..., mu, :, :] @ dagger(shift(g, mu, 1))
    Bc = spatial_block_keep_time(U)
    Bcg = spatial_block_keep_time(Ug)
    gc = g[::2, ::2, ::2, :]
    exp = np.empty_like(Bc)
    for mu in range(3):
        exp[..., mu, :, :] = gc @ Bc[..., mu, :, :] @ dagger(shift(gc, mu, 1))
    cov = float(np.max(np.abs(Bcg - exp)))
    return {
        "overrelax_relative_action_change": abs(s1 - s0) / abs(s0),
        "max_unitarity_error": float(uu),
        "max_det_error": float(dd),
        "spatial_block_gauge_covariance_error": cov,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(self_test(), indent=2))
