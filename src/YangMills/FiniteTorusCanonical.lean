import FiniteLatticeLinks
import Mathlib.Data.Fintype.Basic

namespace FiniteTorusCanonical

noncomputable section

open FiniteTorusReflection
open FiniteLatticeLinks

/-!
# Canonical Finite Torus Site Set

Search tags: `YM-FINITE-TORUS-CANONICAL`, `YM-LPOS-SIDE-CONDITION`,
`YM-CANONICAL-SITE-FINSET`, `YM-WILSON-CANONICAL-ACTION`.

This module closes the side condition exposed by `FiniteLatticeLinks`: the
Wilson action is finite only after a finite site set is supplied.  We do not
install a global `Fintype (FiniteTorus4 L)` instance, because the `L = 0` case
is not the finite cyclic torus needed by the lattice proof.  Instead, every
canonical enumeration carries the explicit hypothesis `0 < L`.
-/

/-- Coordinate equivalence between the finite torus structure and the product of
its four periodic coordinates. -/
def finiteTorus4EquivTuple (L : Nat) :
    FiniteTorus4 L ≃ (ZMod L × ZMod L × ZMod L × ZMod L) where
  toFun := fun p => (p.time, p.x1, p.x2, p.x3)
  invFun := fun t =>
    { time := t.1, x1 := t.2.1, x2 := t.2.2.1, x3 := t.2.2.2 }
  left_inv := by
    intro p
    cases p
    rfl
  right_inv := by
    intro t
    rcases t with ⟨time, x1, x2, x3⟩
    rfl

/-- Local finite-type structure for `FiniteTorus4 L`, available only from the
explicit positive-length side condition. -/
@[reducible] def fintypeFiniteTorus4 {L : Nat} (hL : 0 < L) :
    Fintype (FiniteTorus4 L) := by
  letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
  exact Fintype.ofEquiv (ZMod L × ZMod L × ZMod L × ZMod L)
    (finiteTorus4EquivTuple L).symm

/-- Coordinate equivalence between lattice links and a site-direction pair. -/
def latticeLinkEquivTuple (L : Nat) :
    LatticeLink L ≃ (FiniteTorus4 L × LatticeDirection) where
  toFun := fun e => (e.source, e.direction)
  invFun := fun t => { source := t.1, direction := t.2 }
  left_inv := by
    intro e
    cases e
    rfl
  right_inv := by
    intro t
    rcases t with ⟨source, direction⟩
    rfl

/-- Local finite-type structure for directed lattice links, available from the
same positive-length side condition as the canonical site set. -/
@[reducible] def fintypeLatticeLink {L : Nat} (hL : 0 < L) :
    Fintype (LatticeLink L) := by
  letI : Fintype (FiniteTorus4 L) := fintypeFiniteTorus4 hL
  exact Fintype.ofEquiv (FiniteTorus4 L × LatticeDirection)
    (latticeLinkEquivTuple L).symm

/-- The canonical full-site finite set for the positive-length finite torus. -/
def canonicalSiteFinset {L : Nat} (hL : 0 < L) : Finset (FiniteTorus4 L) := by
  letI : Fintype (FiniteTorus4 L) := fintypeFiniteTorus4 hL
  exact Finset.univ

/-- The canonical site finite set covers every torus site. -/
theorem mem_canonicalSiteFinset {L : Nat} (hL : 0 < L)
    (p : FiniteTorus4 L) :
    p ∈ canonicalSiteFinset hL := by
  unfold canonicalSiteFinset
  simp

/-- Set-level form of canonical-site coverage. -/
theorem canonicalSiteFinset_coe_eq_univ {L : Nat} (hL : 0 < L) :
    (canonicalSiteFinset hL : Set (FiniteTorus4 L)) = Set.univ := by
  ext p
  simp [mem_canonicalSiteFinset hL p]

/-- A finite lattice package with an explicit positive length and a covering site
set.  The canonical constructor below supplies the full-site set. -/
structure FiniteLattice (L : Nat) where
  length_pos : 0 < L
  sites : Finset (FiniteTorus4 L)
  sites_cover : ∀ p : FiniteTorus4 L, p ∈ sites

namespace FiniteLattice

/-- Canonical positive-length finite lattice using all sites of `FiniteTorus4 L`. -/
def canonical {L : Nat} (hL : 0 < L) : FiniteLattice L where
  length_pos := hL
  sites := canonicalSiteFinset hL
  sites_cover := mem_canonicalSiteFinset hL

@[simp] theorem canonical_sites {L : Nat} (hL : 0 < L) :
    (canonical hL).sites = canonicalSiteFinset hL :=
  rfl

/-- Wilson action over the finite lattice's supplied site set. -/
def wilsonAction {L : Nat} (Λ : FiniteLattice L)
    (β : ℝ) (U : LinkField L) : ℝ :=
  wilsonActionOn Λ.sites β U

/-- The canonical finite-lattice Wilson action is exactly `wilsonActionOn` with
the canonical full-site finite set supplied. -/
theorem canonical_wilsonAction_eq {L : Nat} (hL : 0 < L)
    (β : ℝ) (U : LinkField L) :
    (canonical hL).wilsonAction β U =
      wilsonActionOn (canonicalSiteFinset hL) β U :=
  rfl

end FiniteLattice

/-- Canonical Wilson action on the positive-length finite torus. -/
def canonicalWilsonAction {L : Nat} (hL : 0 < L)
    (β : ℝ) (U : LinkField L) : ℝ :=
  wilsonActionOn (canonicalSiteFinset hL) β U

/-- Canonical finite Wilson geometry packages the canonical site set for the
geometry receiver used downstream. -/
structure CanonicalFiniteWilsonGeometry (L : Nat) where
  length_pos : 0 < L
  β : ℝ
  linkField : LinkField L
  measureData : LinkFieldMeasureData L

/-- Forget the canonical side-condition package back to the finite Wilson
geometry expected by `FiniteLatticeLinks`. -/
def CanonicalFiniteWilsonGeometry.toFiniteWilsonGeometry {L : Nat}
    (G : CanonicalFiniteWilsonGeometry L) : FiniteWilsonGeometry L where
  sites := canonicalSiteFinset G.length_pos
  β := G.β
  linkField := G.linkField
  measureData := G.measureData

/-- The packaged canonical action agrees with the explicit canonical Wilson
action. -/
theorem CanonicalFiniteWilsonGeometry.action_eq {L : Nat}
    (G : CanonicalFiniteWilsonGeometry L) :
    G.toFiniteWilsonGeometry.action =
      canonicalWilsonAction G.length_pos G.β G.linkField :=
  rfl

end

end FiniteTorusCanonical