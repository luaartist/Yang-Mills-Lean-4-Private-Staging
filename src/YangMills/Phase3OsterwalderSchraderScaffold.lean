import Phase3UniformSpectralBoundScaffold

noncomputable section

/-!
# Phase 3 Osterwalder-Schrader Scaffold

This module records the Phase 3c OS boundary: after the directed system,
Gaussian projection, and uniform spectral-bound scaffolds are fixed, the
existing nat-infinite harness also supplies the OS reconstruction object and its
`allObligations` proof. The Wightman limit remains explicit at this boundary.
-/

/--
Phase 3c OS scaffold: supplies the `osterwalder_schrader` field for an existing
Phase 3 uniform spectral-bound scaffold.
-/
structure Phase3OsterwalderSchraderScaffold
    (S : Phase3ReconstructionLiftScaffold)
    (U : Phase3UniformSpectralBoundScaffold S) where
  osterwalder_schrader : OsterwalderSchraderReconstruction S.directed_system
  os_discharged : osterwalder_schrader.allObligations

/--
Canonical Phase 3c OS scaffold on the nat-infinite reconstruction surface.
-/
def phase3NatInfiniteOsterwalderSchraderScaffold :
    Phase3OsterwalderSchraderScaffold
      phase3ReconstructionLiftScaffold
      phase3NatInfiniteUniformSpectralBoundScaffold where
  osterwalder_schrader := natInfiniteOsterwalderSchraderReconstruction
  os_discharged := natInfiniteOsterwalderSchraderReconstruction_allObligations

@[simp] theorem phase3NatInfiniteOsterwalderSchraderScaffold_osterwalder_schrader :
    phase3NatInfiniteOsterwalderSchraderScaffold.osterwalder_schrader =
      natInfiniteOsterwalderSchraderReconstruction :=
  rfl

/--
After the OS scaffold, only Wightman reconstruction data remain to produce a
full `ContinuumLiftObligations` value from the nat-infinite scaffold chain.
-/
def Phase3OsterwalderSchraderScaffold.toContinuumLiftObligations
    {S : Phase3ReconstructionLiftScaffold}
    {U : Phase3UniformSpectralBoundScaffold S}
    (O : Phase3OsterwalderSchraderScaffold S U)
    (wightman_limit : WightmanLimitCertificate S.directed_system) :
    ContinuumLiftObligations :=
  U.toContinuumLiftObligations
    O.osterwalder_schrader
    wightman_limit

@[simp] theorem phase3NatInfiniteOsterwalderSchraderScaffold_to_natInfinite :
    phase3NatInfiniteOsterwalderSchraderScaffold.toContinuumLiftObligations
        natInfiniteWightmanLimitCertificate =
      natInfiniteContinuumLiftObligations :=
  rfl

end