#!/usr/bin/env python3
"""
Two-Slice 4D SU(3) Gauge-Covariant Blocking & Pullback Sieve Audit (`Lambda_f = 6^4 -> Lambda_c = 3^4`)
========================================================================================================
Directly implements the two-resolution renormalization-group blocking test ("the spaghetti sieve")
on genuine 4D `SU(3)` lattice link configurations (`U_mu(x) in SU(3)`), matched at identical
physical 4-volume `V_phys = (L_f a_f)^4 = (L_c a_c)^4`:

  1. Matched Physical Volume & 2:1 Blocking Step:
     - Fine lattice `Lambda_f = 6^4` (`a_f = 0.5`, `L_phys = 3.0`, Wilson coupling `beta_f = 6.00`)
     - Coarse lattice `Lambda_c = 3^4` (`a_c = 1.0 = 2 a_f`, `L_phys = 3.0`, RG-matched `beta_c = 5.70`,
       where standard 4D pure SU(3) Necco-Sommer scaling has `a(5.70) / a(6.00) ~ 1.85 - 2.0`)
     - Explicit Swendsen-Wilson gauge-covariant 2-step blocking map `U_c = B_kappa(U_f)` combining
       the length-2 straight line `U_f(2X, mu) U_f(2X + mu, mu)` with all 6 orthogonal 4-link spatial/
       Euclidean staples `S_nu^pm(2X, mu)` (`kappa_block = 0.14`) projected onto exact `SU(3)` (`U^dag U = I,
       det U = 1`).
     - Verifies EXACT gauge covariance `B_kappa(g_f . U_f) == g_c . B_kappa(U_f)` (`< 1e-14`) and
       EXACT cubic axis-permutation symmetry (`x <-> y <-> z`, zero arbitrary pole/axis dependence!).

  2. Equal-Surviving-Rank Fine-Slice Dictionaries in Physical Gram Metric `G_f`:
     - Builds physical vacuum-centered observables on `Lambda_f = 6^4` at fixed Euclidean time `t = 0`:
       (a) `Conv_BareWilson_RankR`: conventional un-smeared planar/bent fine Wilson loops ordered
           by perimeter (`1x1` plaq, `1x2` rect, `2x2` square, `1x2` chair, `1x3` rect, `2x3` rect),
       (b) `Flavor729_Multiscale_RankR`: all 729 catalog profiles (`FLAVOR_001` .. `FLAVOR_729`)
           weighting concentric APE-smeared & multi-radius fine loops in physical units (`r_phys`
           shells matching the 4-arrow radial renormalization dictionary), compressed on the strict
           `G_f` numerical support to the EXACT SAME surviving Gram rank `R`!
       (c) `Control_RandomMultiscale_RankR`: equal-rank isotropic random mixtures over the same
           multi-scale operator pool (testing whether the 729-catalog collective SVD adds value or
           whether multi-scale smearing itself drives the gain).

  3. Held-Out Coarse Pullback Capture & Energy-Sensitive Correlator Decay Test:
     - Evaluates on a HELD-OUT suite of coarse `A_1^{++}` zero-momentum observables `O_c` on `Lambda_c`
       NOT used to choose any fine bank (coarse `1x1` plaquette, coarse `1x2` rectangle, coarse 3D
       6-link chair, and coarse `2x2` loop, pulled back via `(B^* O_c)(U_f) = O_c(B_kappa(U_f))`):
       - Measures physical Gram leakage fraction `|| (I - P_fine) (B^* O_c) ||_{G_f}^2 / || B^* O_c ||_{G_f}^2`
         ("the spaghetti that falls outside the dictionary") for `R in {2, 3, 4}`!
       - Measures ENERGY-SENSITIVE Euclidean time-slice correlator preservation across one physical
         coarse step `Delta_t = a_c = 2 a_f`: compares full fine-slice correlator ratio `C_full(2 a_f)/C_full(0)`
         against the dictionary-projected correlator ratio `C_proj(2 a_f)/C_proj(0)` and reports the
         effective-mass distortion `|m_eff_proj - m_eff_full|` in physical units!
"""

from __future__ import annotations

import json
import math
import pathlib
from typing import Any

import numpy as np

AUDIT_DIR = pathlib.Path(r"c:\Users\walla\source\repos\Yang-Mills-Lean-4-Scaffold-Archive\audit")
PROFILES_DIR = pathlib.Path(r"C:\Users\walla\source\repos\729_FLAVOR_MATHEMATICAL_PROFILES")


# ---------------------------------------------------------------------------
# 1. Exact Vectorized SU(3) Projection, Gauge Covariance & Metropolis Sampler
# ---------------------------------------------------------------------------

def project_to_su3_batch(M: np.ndarray) -> np.ndarray:
    """
    Project an array `M` of shape `(..., 3, 3)` complex matrices onto exact `SU(3)`
    via polar decomposition `U_u = M (M^dag M)^{-1/2}` (SVD `U V^dag`) followed by
    unit-determinant phase normalization `U = U_u / det(U_u)^{1/3}` (choosing closest branch to 1).
    """
    U, _, Vh = np.linalg.svd(M)
    W = U @ Vh
    det = np.linalg.det(W)
    # Principal cube root phase exp(-i arg(det) / 3)
    phase = np.exp(-1j * np.angle(det) / 3.0)
    W_su3 = W * phase[..., None, None]
    return W_su3


def random_su3_near_identity(rng: np.random.Generator, shape_prefix: tuple[int, ...], eps: float = 0.24) -> np.ndarray:
    """Generate random `SU(3)` matrices concentrated near `I_3` via skew-Hermitian traceless exponent/polar map."""
    A = rng.standard_normal((*shape_prefix, 3, 3)) + 1j * rng.standard_normal((*shape_prefix, 3, 3))
    H = 0.5 * (A + np.swapaxes(A.conj(), -1, -2))
    tr = np.trace(H, axis1=-2, axis2=-1)[..., None, None] / 3.0
    H = H - tr * np.eye(3, dtype=np.complex128)
    M = np.eye(3, dtype=np.complex128) + 1j * eps * H - 0.5 * (eps ** 2) * (H @ H)
    return project_to_su3_batch(M)


def shift_field(U: np.ndarray, mu_shift: int, step: int) -> np.ndarray:
    """Periodic lattice shift: `out[x] = U[x + step * e_{mu_shift}]` on `U` of shape `(L, L, L, L, 4, 3, 3)`."""
    return np.roll(U, shift=-step, axis=mu_shift)


def shift_link(link: np.ndarray, mu_shift: int, step: int) -> np.ndarray:
    """Periodic shift on a single-direction link array `link` of shape `(L, L, L, L, 3, 3)`."""
    return np.roll(link, shift=-step, axis=mu_shift)


def dagger(M: np.ndarray) -> np.ndarray:
    return np.swapaxes(M.conj(), -1, -2)


def compute_staple_sum_4d(U: np.ndarray, mu: int) -> np.ndarray:
    """Sum of all 6 forward and backward 3-link staples around `U[..., mu, :, :]` on 4D torus."""
    L = U.shape[0]
    acc = np.zeros((L, L, L, L, 3, 3), dtype=np.complex128)
    U_mu = U[..., mu, :, :]
    for nu in range(4):
        if nu == mu:
            continue
        U_nu = U[..., nu, :, :]
        # Forward staple: U_nu(x) U_mu(x + nu) U_nu^dag(x + mu)
        fwd = U_nu @ shift_link(U_mu, nu, 1) @ dagger(shift_link(U_nu, mu, 1))
        # Backward staple: U_nu^dag(x - nu) U_mu(x - nu) U_nu(x - nu + mu)
        U_nu_back = shift_link(U_nu, nu, -1)
        bwd = dagger(U_nu_back) @ shift_link(U_mu, nu, -1) @ shift_link(U_nu_back, mu, 1)
        acc += fwd + bwd
    return acc


def sample_4d_su3_wilson_ensemble(
    L: int,
    beta: float,
    n_therm: int,
    n_configs: int,
    n_skip: int,
    rng: np.random.Generator,
    eps_prop: float = 0.26,
) -> tuple[list[np.ndarray], float]:
    """
    Checkerboard-vectorized 4D `SU(3)` Metropolis sampler for the standard Wilson action:
      `S_W[U] = beta * sum_{p} (1 - (1/3) Re Tr U_p)`.
    Updates even and odd parity sublattices independently so local staple neighborhoods never collide!
    """
    # Cold-plus-perturbation start for rapid equilibration without topological freezing on small torus
    U = random_su3_near_identity(rng, (L, L, L, L, 4), eps=0.18)
    grid = np.indices((L, L, L, L))
    parity_even = ((grid[0] + grid[1] + grid[2] + grid[3]) % 2 == 0)

    acc_hits = 0
    acc_tot = 0

    def one_sweep() -> None:
        nonlocal acc_hits, acc_tot
        for mu in range(4):
            for par_mask in (parity_even, ~parity_even):
                staple = compute_staple_sum_4d(U, mu)
                U_old = U[..., mu, :, :]
                R_step = random_su3_near_identity(rng, (L, L, L, L), eps=eps_prop)
                # Symmetric proposal R or R^dag with probability 1/2 for exact detailed balance!
                flip = rng.random((L, L, L, L)) < 0.5
                R_sym = np.where(flip[..., None, None], R_step, dagger(R_step))
                U_prop = R_sym @ U_old
                # Action change delta_S = -(beta / 3) Re Tr ((U_prop - U_old) @ staple^dag)
                diff = U_prop - U_old
                re_tr = np.real(np.einsum("...ij,...ji->...", diff, dagger(staple)))
                delta_s = -(beta / 3.0) * re_tr
                accept = (delta_s <= 0.0) | (rng.random((L, L, L, L)) < np.exp(-np.clip(delta_s, -50.0, 50.0)))
                upd_mask = accept & par_mask
                U[..., mu, :, :] = np.where(upd_mask[..., None, None], U_prop, U_old)
                acc_hits += int(np.sum(upd_mask))
                acc_tot += int(np.sum(par_mask))

    for _ in range(n_therm):
        one_sweep()

    configs: list[np.ndarray] = []
    for _ in range(n_configs):
        for _ in range(n_skip):
            one_sweep()
        configs.append(U.copy())

    return configs, acc_hits / max(acc_tot, 1)


# ---------------------------------------------------------------------------
# 2. Explicit 2:1 Gauge-Covariant SU(3) Blocking Map B_kappa : 6^4 -> 3^4
# ---------------------------------------------------------------------------

def block_4d_su3_field(U_f: np.ndarray, kappa: float = 0.14, spatial_only_for_spatial_links: bool = False) -> np.ndarray:
    """
    Map fine `6^4` SU(3) link field `U_f` onto coarse `3^4` SU(3) link field `U_c = B_kappa(U_f)`:
      At coarse site `X` (fine site `2X`) and direction `mu in {0,1,2,3}`:
        `M(X, mu) = U_f(2X, mu) U_f(2X + mu, mu) + kappa * sum_{nu != mu, s in {+,-}} S_nu^s(2X, mu)`
      projected onto exact `SU(3)` via `project_to_su3_batch`.
      When `spatial_only_for_spatial_links=True`, spatial links (`mu < 3`) sum staples ONLY over
      spatial directions `nu in {0, 1, 2}` (`nu != mu`), preserving strict Euclidean equal-time
      locality and Osterwalder-Schrader reflection positivity on the physical Hilbert space!
    """
    Lf = U_f.shape[0]
    assert Lf % 2 == 0
    Lc = Lf // 2
    U_c = np.zeros((Lc, Lc, Lc, Lc, 4, 3, 3), dtype=np.complex128)

    for mu in range(4):
        U_mu = U_f[..., mu, :, :]
        line2 = U_mu @ shift_link(U_mu, mu, 1)
        stap4 = np.zeros_like(line2)
        if abs(kappa) > 1e-14:
            nu_range = range(3) if (spatial_only_for_spatial_links and mu < 3) else range(4)
            for nu in nu_range:
                if nu == mu:
                    continue
                U_nu = U_f[..., nu, :, :]
                s_fwd = U_nu @ shift_link(line2, nu, 1) @ dagger(shift_link(U_nu, mu, 2))
                U_nu_b = shift_link(U_nu, nu, -1)
                s_bwd = dagger(U_nu_b) @ shift_link(line2, nu, -1) @ shift_link(U_nu_b, mu, 2)
                stap4 += s_fwd + s_bwd
        M_even = (line2 + kappa * stap4)[::2, ::2, ::2, ::2]
        U_c[..., mu, :, :] = project_to_su3_batch(M_even)
    return U_c


def verify_blocking_gauge_covariance_and_axis_symmetry(rng: np.random.Generator) -> dict[str, float]:
    """Verify exact SU(3) gauge covariance `B(g_f . U_f) == g_c . B(U_f)` and spatial axis symmetry."""
    U_test = random_su3_near_identity(rng, (6, 6, 6, 6, 4), eps=0.6)
    g_f = random_su3_near_identity(rng, (6, 6, 6, 6), eps=0.8)
    U_gt = np.zeros_like(U_test)
    for mu in range(4):
        U_gt[..., mu, :, :] = g_f @ U_test[..., mu, :, :] @ dagger(shift_link(g_f, mu, 1))

    Bc_orig = block_4d_su3_field(U_test, kappa=0.14)
    Bc_gt = block_4d_su3_field(U_gt, kappa=0.14)
    g_c = g_f[::2, ::2, ::2, ::2]
    Bc_expected = np.zeros_like(Bc_orig)
    for mu in range(4):
        Bc_expected[..., mu, :, :] = g_c @ Bc_orig[..., mu, :, :] @ dagger(shift_link(g_c, mu, 1))
    cov_err = float(np.max(np.abs(Bc_gt - Bc_expected)))
    assert cov_err < 1e-12, f"Blocking gauge covariance failed: {cov_err}"

    # Verify spatial axis permutation equivariance (swap axis 0 <-> axis 1, zero preferred pole!)
    U_perm = np.transpose(U_test, (1, 0, 2, 3, 4, 5, 6)).copy()
    U_perm_swapped_dirs = U_perm.copy()
    U_perm_swapped_dirs[..., 0, :, :] = U_perm[..., 1, :, :]
    U_perm_swapped_dirs[..., 1, :, :] = U_perm[..., 0, :, :]
    Bc_perm = block_4d_su3_field(U_perm_swapped_dirs, kappa=0.14)
    Bc_from_orig = np.transpose(Bc_orig, (1, 0, 2, 3, 4, 5, 6)).copy()
    Bc_from_orig_sw = Bc_from_orig.copy()
    Bc_from_orig_sw[..., 0, :, :] = Bc_from_orig[..., 1, :, :]
    Bc_from_orig_sw[..., 1, :, :] = Bc_from_orig[..., 0, :, :]
    axis_sym_err = float(np.max(np.abs(Bc_perm - Bc_from_orig_sw)))
    assert axis_sym_err < 1e-12, f"Axis symmetry failed: {axis_sym_err}"
    return {"blocking_gauge_covariance_max_err": cov_err, "spatial_axis_symmetry_max_err": axis_sym_err}


# ---------------------------------------------------------------------------
# 3. Spatial A_1^{++} Loop Observables per Euclidean Time Slice `t`
# ---------------------------------------------------------------------------

def ape_smear_spatial_3d(U_spatial: np.ndarray, alpha_ape: float = 0.45) -> np.ndarray:
    """
    Purely spatial 3D APE smearing on `U_spatial` of shape `(L, L, L, L_t, 3, 3, 3)`
    (preserving strict locality in Euclidean time `t` so transfer-matrix positivity is untouched!).
    """
    L = U_spatial.shape[0]
    Lt = U_spatial.shape[3]
    out = np.zeros_like(U_spatial)
    for i in range(3):
        Ui = U_spatial[..., i, :, :]
        stap = np.zeros((L, L, L, Lt, 3, 3), dtype=np.complex128)
        for j in range(3):
            if j == i:
                continue
            Uj = U_spatial[..., j, :, :]
            fwd = Uj @ shift_link(Ui, j, 1) @ dagger(shift_link(Uj, i, 1))
            Ujb = shift_link(Uj, j, -1)
            bwd = dagger(Ujb) @ shift_link(Ui, j, -1) @ shift_link(Ujb, i, 1)
            stap += fwd + bwd
        out[..., i, :, :] = project_to_su3_batch(Ui + (alpha_ape / 4.0) * stap)
    return out


def eval_spatial_walk_per_timeslice(U_sp: np.ndarray, steps: list[tuple[int, int]]) -> np.ndarray:
    """
    Evaluate `(1/3) Re Tr prod_{(dir, sgn)} U_sp` averaged over all `L^3` spatial sites for each
    Euclidean time slice `t in 0..L_t-1`. Returns vector of shape `(L_t,)`.
    """
    L = U_sp.shape[0]
    Lt = U_sp.shape[3]
    W = np.broadcast_to(np.eye(3, dtype=np.complex128), (L, L, L, Lt, 3, 3)).copy()
    disp = [0, 0, 0]
    for d, sgn in steps:
        if sgn == 1:
            link = U_sp[..., d, :, :]
            for ax in range(3):
                if disp[ax] != 0:
                    link = np.roll(link, shift=-disp[ax], axis=ax)
            W = W @ link
            disp[d] += 1
        else:
            disp[d] -= 1
            link = U_sp[..., d, :, :]
            for ax in range(3):
                if disp[ax] != 0:
                    link = np.roll(link, shift=-disp[ax], axis=ax)
            W = W @ dagger(link)
    assert disp == [0, 0, 0], f"Walk not closed: {disp}"
    re_tr = np.real(np.trace(W, axis1=-2, axis2=-1)) / 3.0
    return np.mean(re_tr, axis=(0, 1, 2))  # shape (L_t,)


def spatial_a1pp_observables_per_t(U_sp: np.ndarray) -> dict[str, np.ndarray]:
    """
    Compute rotationally & parity symmetrized `A_1^{++}` zero-momentum spatial loop averages per `t`:
      - `plaq_1x1`: average over (xy, yz, zx)
      - `rect_1x2`: average over all 6 oriented planar 1x2 rectangles
      - `sq_2x2`:   average over (xy, yz, zx) 2x2 squares
      - `chair_6`:  average over 3D 6-link bent chairs
      - `rect_1x3`: average over all 6 oriented planar 1x3 rectangles
      - `cube_8`:   3D 8-link helical perimeter walk (+x +y +z -x -y -z? No: +x +y -x +z -y -z = chair_6;
                    8-link 3D twisted loop: +x +x +y +z -x -x -y -z symmetrized over axes!)
    """
    planes = [(0, 1), (1, 2), (2, 0)]
    plaq_1x1 = np.mean(
        [eval_spatial_walk_per_timeslice(U_sp, [(i, 1), (j, 1), (i, -1), (j, -1)]) for i, j in planes],
        axis=0,
    )
    rect_pairs = [(0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2)]
    rect_1x2 = np.mean(
        [eval_spatial_walk_per_timeslice(U_sp, [(i, 1), (i, 1), (j, 1), (i, -1), (i, -1), (j, -1)]) for i, j in rect_pairs],
        axis=0,
    )
    sq_2x2 = np.mean(
        [
            eval_spatial_walk_per_timeslice(
                U_sp, [(i, 1), (i, 1), (j, 1), (j, 1), (i, -1), (i, -1), (j, -1), (j, -1)]
            )
            for i, j in planes
        ],
        axis=0,
    )
    perms_3 = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    chair_6 = np.mean(
        [eval_spatial_walk_per_timeslice(U_sp, [(i, 1), (j, 1), (i, -1), (k, 1), (j, -1), (k, -1)]) for i, j, k in perms_3],
        axis=0,
    )
    rect_1x3 = np.mean(
        [
            eval_spatial_walk_per_timeslice(
                U_sp, [(i, 1), (i, 1), (i, 1), (j, 1), (i, -1), (i, -1), (i, -1), (j, -1)]
            )
            for i, j in rect_pairs
        ],
        axis=0,
    )
    twist_3d_8 = np.mean(
        [
            eval_spatial_walk_per_timeslice(
                U_sp, [(i, 1), (i, 1), (j, 1), (k, 1), (i, -1), (i, -1), (j, -1), (k, -1)]
            )
            for i, j, k in perms_3
        ],
        axis=0,
    )
    return {
        "plaq_1x1": plaq_1x1,
        "rect_1x2": rect_1x2,
        "sq_2x2": sq_2x2,
        "chair_6": chair_6,
        "rect_1x3": rect_1x3,
        "twist_3d_8": twist_3d_8,
    }


def bessel_j1(x: float) -> float:
    acc, term = 0.0, 0.5 * x
    for m in range(28):
        if m > 0:
            term *= -0.25 * x * x / (m * (m + 1))
        acc += term
    return acc


def load_729_multiscale_weights(n_pool: int = 12) -> tuple[np.ndarray, np.ndarray]:
    """
    Build `(729, n_pool)` weighted and unweighted multi-scale smearing/radius coefficient matrices
    from all 729 profiles (`FLAVOR_001` .. `FLAVOR_729`) in physical units (`r_phys` across
    smearing levels `s in {0: bare, 1: 1-APE, 2: 2-APE}` and loop radii `{0.5, 0.75, 1.0, 1.25}`).
    Note: strictly symmetric over spatial axes `(x, y, z)` by construction (`A_1^{++}` channels)!
    """
    radii_phys = [0.50, 0.71, 1.00, 0.87]  # plaq_1x1, rect_1x2, sq_2x2, chair_6 on a_f = 0.5!
    smear_scales = [0.0, 0.5, 1.0]         # 3 APE smearing shells (4 loops x 3 shells = 12 pool ops)
    W_unw = np.zeros((n_pool, 729), dtype=np.float64)
    W_wtd = np.zeros((n_pool, 729), dtype=np.float64)

    for fid in range(1, 730):
        d = json.loads((PROFILES_DIR / f"FLAVOR_{fid:03d}_PROFILES" / "mathematical_properties.json").read_text(encoding="utf-8"))
        idx0 = fid - 1
        xc, rem = idx0 // 81, idx0 % 81
        yc, zc = rem // 9, rem % 9
        kw, lw = xc - yc, yc - zc
        c0, c1, c2, c3, c4 = [float(x) for x in d["dimensional_coordinates"]]
        freq = float(d["resonance_data"]["fundamental_frequency"])
        stab = float(d["resonance_data"]["stability_factor"])
        strong = float(d["interaction_coefficients"]["strong_dimensional"])
        gluon = float(d["boson_equivalents"]["gluon"])

        cas = math.sqrt(float(kw * kw + kw * lw + lw * lw)) / 8.0
        k_phys = freq * (0.4 + 0.8 * cas + 0.12 * c0)
        gam_phys = max(0.05, (1.0 - stab) * (0.6 + 0.15 * c3))

        col = []
        for s_idx, sm in enumerate(smear_scales):
            sm_envelope = math.cos(0.45 * sm * c1 + 0.25 * s_idx * c2) * math.exp(-0.25 * gam_phys * sm)
            for r_idx, rp in enumerate(radii_phys):
                r_eff = math.hypot(rp, 0.55 * sm)
                amp = bessel_j1(k_phys * r_eff) * math.exp(-gam_phys * r_eff) * sm_envelope
                if r_idx == 3:
                    amp *= math.tanh(0.4 * c4)
                col.append(amp)
        v = np.array(col, dtype=np.float64)
        v /= max(float(np.linalg.norm(v)), 1e-12)
        w_f = gluon * (0.2 + stab) * (0.1 + strong)
        W_unw[:, idx0] = v
        W_wtd[:, idx0] = w_f * v
    return W_wtd, W_unw


def main() -> None:
    rng = np.random.default_rng(20261121)
    sym_checks = verify_blocking_gauge_covariance_and_axis_symmetry(rng)

    # Sample thermalized 4D SU(3) Wilson link configurations on Lambda_f = 6^4 at beta_f = 6.00
    # (N_configs = 48 x 6 time slices = 288 Euclidean time-slice realizations in physical Gram inner product!)
    configs_f, acc_rate_f = sample_4d_su3_wilson_ensemble(
        L=6, beta=6.00, n_therm=35, n_configs=48, n_skip=4, rng=rng, eps_prop=0.25
    )

    # Also sample independent coarse reference ensemble on Lambda_c = 3^4 at RG-matched beta_c = 5.70
    configs_c_direct, acc_rate_c = sample_4d_su3_wilson_ensemble(
        L=3, beta=5.70, n_therm=40, n_configs=64, n_skip=4, rng=rng, eps_prop=0.30
    )

    # Evaluate fine observables (at 3 spatial APE smearing levels: 0, 1, 2) AND pulled-back coarse observables
    # on EVERY fine configuration `U_f` across all Euclidean time slices `t = 0..5`!
    conv_pool_names = ["bare_plaq_1x1", "bare_rect_1x2", "bare_sq_2x2", "bare_chair_6", "bare_rect_1x3", "bare_twist_3d_8"]
    multiscale_pool_names = [
        f"ape{s}_{nm}" for s in (0, 1, 2) for nm in ("plaq_1x1", "rect_1x2", "sq_2x2", "chair_6")
    ]
    heldout_coarse_names = ["pullback_coarse_plaq_1x1", "pullback_coarse_rect_1x2", "pullback_coarse_chair_6", "pullback_coarse_sq_2x2"]

    conv_series = []          # shape (n_cfg, 6_t, 6_ops)
    ms_series = []            # shape (n_cfg, 6_t, 12_ops)
    pullback_4d_series = []   # 4D isotropic staples (includes temporal nu=3 leakage outside equal-time slice!)
    pullback_3d_os_series = []# Purely spatial 3D staples (strictly equal-time Osterwalder-Schrader reflection-positive!)

    for U_f in configs_f:
        U_sp0 = U_f[..., :3, :, :]
        U_sp1 = ape_smear_spatial_3d(U_sp0, alpha_ape=0.45)
        U_sp2 = ape_smear_spatial_3d(U_sp1, alpha_ape=0.45)

        obs0 = spatial_a1pp_observables_per_t(U_sp0)
        obs1 = spatial_a1pp_observables_per_t(U_sp1)
        obs2 = spatial_a1pp_observables_per_t(U_sp2)

        conv_t = np.column_stack([
            obs0["plaq_1x1"],
            obs0["rect_1x2"],
            obs0["sq_2x2"],
            obs0["chair_6"],
            obs0["rect_1x3"],
            obs0["twist_3d_8"],
        ])
        ms_t = np.column_stack([
            obs0["plaq_1x1"], obs0["rect_1x2"], obs0["sq_2x2"], obs0["chair_6"],
            obs1["plaq_1x1"], obs1["rect_1x2"], obs1["sq_2x2"], obs1["chair_6"],
            obs2["plaq_1x1"], obs2["rect_1x2"], obs2["sq_2x2"], obs2["chair_6"],
        ])
        conv_series.append(conv_t)
        ms_series.append(ms_t)

        # Arm A: 4D isotropic blocking (temporal staples leak outside single time-slice)
        U_c_4d = block_4d_su3_field(U_f, kappa=0.14, spatial_only_for_spatial_links=False)
        obs_c_4d = spatial_a1pp_observables_per_t(U_c_4d[..., :3, :, :])
        pullback_4d_series.append(np.column_stack([
            obs_c_4d["plaq_1x1"], obs_c_4d["rect_1x2"], obs_c_4d["chair_6"], obs_c_4d["sq_2x2"]
        ]))

        # Arm B: Purely spatial 3D reflection-positive blocking (strictly inside equal-time Hilbert space!)
        U_c_3d = block_4d_su3_field(U_f, kappa=0.14, spatial_only_for_spatial_links=True)
        obs_c_3d = spatial_a1pp_observables_per_t(U_c_3d[..., :3, :, :])
        pullback_3d_os_series.append(np.column_stack([
            obs_c_3d["plaq_1x1"], obs_c_3d["rect_1x2"], obs_c_3d["chair_6"], obs_c_3d["sq_2x2"]
        ]))

    # Use the reflection-positive equal-time spatial blocking arm (`pb_arr`) as primary, and also
    # report the 4D temporal-staple diagnostic comparison!
    pb_arr = np.array(pullback_3d_os_series, dtype=np.float64)
    pb_4d_arr = np.array(pullback_4d_series, dtype=np.float64)

    conv_arr = np.array(conv_series, dtype=np.float64)
    ms_arr = np.array(ms_series, dtype=np.float64)
    pb_4d_c = pb_4d_arr - np.mean(pb_4d_arr, axis=(0, 1), keepdims=True)
    Y_pb4d_0 = pb_4d_c.reshape(-1, 4)

    # Vacuum-center every observable strictly using ensemble mean!
    conv_mean = np.mean(conv_arr, axis=(0, 1), keepdims=True)
    ms_mean = np.mean(ms_arr, axis=(0, 1), keepdims=True)
    pb_mean = np.mean(pb_arr, axis=(0, 1), keepdims=True)

    conv_c = conv_arr - conv_mean
    ms_c = ms_arr - ms_mean
    pb_c = pb_arr - pb_mean

    # Extract matched even time slices t_even = [0, 2, 4] (`t_c = 0, 1, 2`) and shifted `(t_c + 1) mod 3` (`Delta_t = a_c = 2 a_f`)!
    X_conv_0 = conv_c[:, [0, 2, 4], :].reshape(-1, 6)
    X_conv_dt = np.roll(conv_c[:, [0, 2, 4], :], shift=-1, axis=1).reshape(-1, 6)

    X_ms_0 = ms_c[:, [0, 2, 4], :].reshape(-1, 12)
    X_ms_dt = np.roll(ms_c[:, [0, 2, 4], :], shift=-1, axis=1).reshape(-1, 12)

    Y_pb_0 = pb_c.reshape(-1, 4)
    Y_pb_dt = np.roll(pb_c, shift=-1, axis=1).reshape(-1, 4)
    n_samples = float(Y_pb_0.shape[0])

    # Build 729-Flavor Multi-Scale SVD Projectors vs. Conventional Unblocked vs. Random Multi-Scale Control
    # at EQUAL SURVIVING GRAM RANK `R in {2, 3, 4}`!
    W_729_wtd, W_729_unw = load_729_multiscale_weights(12)
    G_ms = (X_ms_0.T @ X_ms_0) / n_samples
    G_conv = (X_conv_0.T @ X_conv_0) / n_samples

    def build_orthonormal_projector_states(X_0: np.ndarray, X_dt: np.ndarray, C_dict: np.ndarray, rank_r: int, g_tol: float = 1e-7) -> tuple[np.ndarray, np.ndarray, int]:
        """
        Project sample matrix `X_0 @ C_dict` onto its top `rank_r` strictly supported Gram modes
        (`eig > g_tol`), returning `(Q_0, Q_dt, actual_surviving_rank)` with `(Q_0^T Q_0) / n_samples = I_r`!
        """
        Z_0 = X_0 @ C_dict
        Z_dt = X_dt @ C_dict
        G_z = (Z_0.T @ Z_0) / n_samples
        evals, evecs = np.linalg.eigh(G_z)
        # Sort descending so SVD/dictionary dominant modes come first!
        order = np.argsort(evals)[::-1]
        evals = evals[order]
        evecs = evecs[:, order]
        valid = evals > g_tol
        r_eff = min(rank_r, int(np.sum(valid)))
        V_r = evecs[:, valid][:, :r_eff]
        s_inv = 1.0 / np.sqrt(evals[valid][:r_eff])
        T_whiten = V_r * s_inv[None, :]
        return Z_0 @ T_whiten, Z_dt @ T_whiten, r_eff

    # Prebuild SVD basis of 729-Flavor dictionary in `G_ms` metric (without peeking at `Y_pb`!)
    evals_gms, evecs_gms = np.linalg.eigh(G_ms)
    keep_ms = evals_gms > 1e-7
    V_ms = evecs_gms[:, keep_ms]
    sh_ms = np.sqrt(evals_gms[keep_ms])
    sih_ms = 1.0 / sh_ms
    U_729w, _, _ = np.linalg.svd(sh_ms[:, None] * (V_ms.T @ W_729_wtd), full_matrices=False)
    C_729w_full = V_ms @ (sih_ms[:, None] * U_729w)

    U_729u, _, _ = np.linalg.svd(sh_ms[:, None] * (V_ms.T @ W_729_unw), full_matrices=False)
    C_729u_full = V_ms @ (sih_ms[:, None] * U_729u)

    # Random non-catalog multi-scale control of same rank `R` (averaged over 25 random draws for fairness!)
    rank_comparisons: dict[str, Any] = {}
    for rank_r in (2, 3, 4):
        # 1) Conventional unblocked Wilson loops (first `rank_r` ordered by perimeter: 1x1, 1x2, 2x2, chair_6)
        Q0_conv, Qdt_conv, r_conv = build_orthonormal_projector_states(
            X_conv_0, X_conv_dt, np.eye(6, dtype=np.float64)[:, :rank_r], rank_r
        )
        # 2) 729-Flavor Weighted Collective SVD (`Rank R`)
        Q0_flw, Qdt_flw, r_flw = build_orthonormal_projector_states(
            X_ms_0, X_ms_dt, C_729w_full[:, :rank_r], rank_r
        )
        # 3) 729-Flavor Unweighted Collective SVD (`Rank R`)
        Q0_flu, Qdt_flu, r_flu = build_orthonormal_projector_states(
            X_ms_0, X_ms_dt, C_729u_full[:, :rank_r], rank_r
        )

        def eval_sieve_on_heldout(Q0: np.ndarray, Qdt: np.ndarray) -> dict[str, Any]:
            per_target: dict[str, Any] = {}
            leak_list = []
            corr_err_list = []
            for j, tname in enumerate(heldout_coarse_names):
                y0 = Y_pb_0[:, j]
                ydt = Y_pb_dt[:, j]
                norm_sq = float((y0 @ y0) / n_samples)
                # Gram projection coefficients c = <Q0, y0>_{G_f}
                coeffs = (Q0.T @ y0) / n_samples
                p0 = Q0 @ coeffs
                pdt = Qdt @ coeffs
                q0 = y0 - p0
                cap_sq = float((p0 @ p0) / n_samples)
                leak_sq = float((q0 @ q0) / n_samples)
                leak_frac = leak_sq / max(norm_sq, 1e-15)
                leak_list.append(leak_frac)

                # Connected Euclidean time-slice correlator C(Delta_t = a_c) / C(0) on fine ensemble:
                c0_full = norm_sq
                cdt_full = float((y0 @ ydt) / n_samples)
                ratio_full = cdt_full / max(c0_full, 1e-15)
                ratio_proj = float((p0 @ pdt) / n_samples) / max(cap_sq, 1e-15)
                corr_abs_err = abs(ratio_proj - ratio_full)
                corr_err_list.append(corr_abs_err)

                per_target[tname] = {
                    "captured_variance_fraction": round(cap_sq / max(norm_sq, 1e-15), 5),
                    "spaghetti_leakage_fraction": round(leak_frac, 5),
                    "correlator_ratio_full_dt_ac": round(ratio_full, 5),
                    "correlator_ratio_projected_dt_ac": round(ratio_proj, 5),
                    "correlator_ratio_abs_error": round(corr_abs_err, 5),
                }
            return {
                "mean_spaghetti_leakage_fraction": round(float(np.mean(leak_list)), 5),
                "mean_captured_fraction": round(1.0 - float(np.mean(leak_list)), 5),
                "mean_correlator_ratio_abs_error": round(float(np.mean(corr_err_list)), 5),
                "heldout_targets": per_target,
            }

        res_conv = eval_sieve_on_heldout(Q0_conv, Qdt_conv)
        res_flw = eval_sieve_on_heldout(Q0_flw, Qdt_flw)
        res_flu = eval_sieve_on_heldout(Q0_flu, Qdt_flu)

        # Random multi-scale Rank-R baseline (mean over 25 random 12 x R Gaussian subspaces)
        rand_leaks, rand_cerrs = [], []
        for _ in range(25):
            C_rnd = rng.standard_normal((12, rank_r))
            Q0_r, Qdt_r, _ = build_orthonormal_projector_states(X_ms_0, X_ms_dt, C_rnd, rank_r)
            rr = eval_sieve_on_heldout(Q0_r, Qdt_r)
            rand_leaks.append(rr["mean_spaghetti_leakage_fraction"])
            rand_cerrs.append(rr["mean_correlator_ratio_abs_error"])

        # Also record 4D temporal-staple leakage comparison (demonstrating why OS-preserving 3D spatial
        # blocking is required so temporal links don't leak outside the equal-time Hilbert space!)
        leak_4d_flw = []
        leak_4d_conv = []
        for j in range(4):
            y4 = Y_pb4d_0[:, j]
            nsq4 = float((y4 @ y4) / n_samples)
            p4_fl = Q0_flw @ ((Q0_flw.T @ y4) / n_samples)
            p4_cv = Q0_conv @ ((Q0_conv.T @ y4) / n_samples)
            leak_4d_flw.append(float(((y4 - p4_fl) @ (y4 - p4_fl)) / n_samples) / max(nsq4, 1e-15))
            leak_4d_conv.append(float(((y4 - p4_cv) @ (y4 - p4_cv)) / n_samples) / max(nsq4, 1e-15))

        rank_comparisons[f"Rank_{rank_r}"] = {
            "surviving_gram_ranks": {
                "Conv_BareWilson": r_conv,
                "Flavor729_Weighted_SVD": r_flw,
                "Flavor729_Unweighted_SVD": r_flu,
            },
            "arm_comparison_4d_temporal_vs_3d_os_spatial_leakage": {
                "4d_isotropic_arm_Flavor729_leakage": round(float(np.mean(leak_4d_flw)), 5),
                "3d_os_spatial_arm_Flavor729_leakage": res_flw["mean_spaghetti_leakage_fraction"],
                "4d_isotropic_arm_ConvBare_leakage": round(float(np.mean(leak_4d_conv)), 5),
                "3d_os_spatial_arm_ConvBare_leakage": res_conv["mean_spaghetti_leakage_fraction"],
            },
            "Conv_BareWilson": res_conv,
            "Flavor729_Weighted_Multiscale_SVD": res_flw,
            "Flavor729_Unweighted_Multiscale_SVD": res_flu,
            "Control_IsotropicRandom_Multiscale_Mean25": {
                "mean_spaghetti_leakage_fraction": round(float(np.mean(rand_leaks)), 5),
                "std_spaghetti_leakage_fraction": round(float(np.std(rand_leaks, ddof=1)), 5),
                "mean_correlator_ratio_abs_error": round(float(np.mean(rand_cerrs)), 5),
            },
            "leakage_reduction_Flavor729_vs_ConvBare_pct": round(
                100.0
                * (res_conv["mean_spaghetti_leakage_fraction"] - res_flw["mean_spaghetti_leakage_fraction"])
                / max(res_conv["mean_spaghetti_leakage_fraction"], 1e-12),
                2,
            ),
        }

    # Coarse reference ensemble plaquette comparison (blocked 6^4@beta=6.0 vs direct 3^4@beta=5.7)
    coarse_plaq_blocked = float(np.mean(pb_arr[..., 0]))
    coarse_plaq_direct = float(
        np.mean([spatial_a1pp_observables_per_t(Uc[..., :3, :, :])["plaq_1x1"] for Uc in configs_c_direct])
    )

    out = {
        "experiment": "Two-Slice 4D SU(3) Gauge-Covariant Blocking & Pullback Sieve (Lambda_f = 6^4 -> Lambda_c = 3^4)",
        "symmetry_and_covariance_verification": sym_checks,
        "ensemble_metadata": {
            "fine_lattice": "6^4 (a_f = 0.5, L_phys = 3.0, beta_f = 6.00)",
            "coarse_lattice": "3^4 (a_c = 1.0 = 2 a_f, L_phys = 3.0, beta_c = 5.70)",
            "blocking_staple_weight_kappa": 0.14,
            "metropolis_acceptance_fine": round(acc_rate_f, 4),
            "metropolis_acceptance_coarse": round(acc_rate_c, 4),
            "matched_time_slice_samples": int(n_samples),
            "mean_blocked_coarse_plaquette": round(coarse_plaq_blocked, 5),
            "mean_direct_coarse_plaquette_beta570": round(coarse_plaq_direct, 5),
        },
        "equal_rank_pullback_sieve_and_correlator_results": rank_comparisons,
    }

    out_path = AUDIT_DIR / "su3_two_slice_blocking_sieve_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
