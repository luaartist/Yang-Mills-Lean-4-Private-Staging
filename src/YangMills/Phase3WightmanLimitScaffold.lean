import Phase3OsterwalderSchraderScaffold

noncomputable section

/-!
# Phase 3 Wightman-Limit Scaffold

This module records the second Phase 3c boundary: the existing nat-infinite
harness supplies the Wightman-limit object and its `allObligations` proof. The
complete Phase 3 reconstruction-lift scaffold now reduces to the canonical
`natInfiniteContinuumLiftObligations` by `rfl`.
-/

/--
Phase 3c Wightman scaffold: supplies the `wightman_limit` field for an existing
OS scaffold.
-/
structure Phase3WightmanLimitScaffold
    (S : Phase3ReconstructionLiftScaffold)
    (U : Phase3UniformSpectralBoundScaffold S)
    (O : Phase3OsterwalderSchraderScaffold S U) where
  wightman_limit : WightmanLimitCertificate S.directed_system
  w_discharged : wightman_limit.allObligations

/--
Canonical Phase 3c Wightman scaffold on the nat-infinite reconstruction surface.
-/
def phase3NatInfiniteWightmanLimitScaffold :
    Phase3WightmanLimitScaffold
      phase3ReconstructionLiftScaffold
      phase3NatInfiniteUniformSpectralBoundScaffold
      phase3NatInfiniteOsterwalderSchraderScaffold where
  wightman_limit := natInfiniteWightmanLimitCertificate
  w_discharged := natInfiniteWightmanLimitCertificate_allObligations

@[simp] theorem phase3NatInfiniteWightmanLimitScaffold_wightman_limit :
    phase3NatInfiniteWightmanLimitScaffold.wightman_limit =
      natInfiniteWightmanLimitCertificate :=
  rfl

/--
The complete Phase 3 scaffold chain assembles a full `ContinuumLiftObligations`
record without introducing hidden partial fields.
-/
def Phase3WightmanLimitScaffold.toContinuumLiftObligations
    {S : Phase3ReconstructionLiftScaffold}
    {U : Phase3UniformSpectralBoundScaffold S}
    {O : Phase3OsterwalderSchraderScaffold S U}
    (W : Phase3WightmanLimitScaffold S U O) :
    ContinuumLiftObligations :=
  O.toContinuumLiftObligations W.wightman_limit

@[simp] theorem phase3NatInfiniteWightmanLimitScaffold_to_natInfinite :
    phase3NatInfiniteWightmanLimitScaffold.toContinuumLiftObligations =
      natInfiniteContinuumLiftObligations :=
  rfl

end