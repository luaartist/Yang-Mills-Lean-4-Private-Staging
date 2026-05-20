import Phase3ScaffoldCertificate

noncomputable section

/-!
# Phase 3 Uniform Spectral-Bound Scaffold

This module records the next Phase 3 boundary: after the nat-infinite directed
system and Gaussian projection are fixed, the existing nat-infinite harness also
provides a uniform spectral-bound scaffold. The OS and Wightman reconstruction
fields remain explicit inputs.
-/

/--
Phase 3b scaffold: supplies the `uniform_spectral_bound` field for an existing
Phase 3 reconstruction-lift scaffold.
-/
structure Phase3UniformSpectralBoundScaffold
    (S : Phase3ReconstructionLiftScaffold) where
  uniform_spectral_bound :
    UniformSpectralBoundSurvival S.directed_system S.gaussian_projection

/--
Canonical Phase 3b uniform-bound scaffold on the nat-infinite reconstruction
surface.
-/
def phase3NatInfiniteUniformSpectralBoundScaffold :
    Phase3UniformSpectralBoundScaffold phase3ReconstructionLiftScaffold where
  uniform_spectral_bound := natInfiniteUniformSpectralBoundSurvival

@[simp] theorem phase3NatInfiniteUniformSpectralBoundScaffold_uniform_spectral_bound :
    phase3NatInfiniteUniformSpectralBoundScaffold.uniform_spectral_bound =
      natInfiniteUniformSpectralBoundSurvival :=
  rfl

/--
After Phase 3b, OS and Wightman reconstruction data remain to produce a full
`ContinuumLiftObligations` value from a scaffold.
-/
def Phase3UniformSpectralBoundScaffold.toContinuumLiftObligations
    {S : Phase3ReconstructionLiftScaffold}
    (U : Phase3UniformSpectralBoundScaffold S)
    (osterwalder_schrader : OsterwalderSchraderReconstruction S.directed_system)
    (wightman_limit : WightmanLimitCertificate S.directed_system) :
    ContinuumLiftObligations :=
  S.toContinuumLiftObligations
    U.uniform_spectral_bound
    osterwalder_schrader
    wightman_limit

@[simp] theorem phase3NatInfiniteUniformSpectralBoundScaffold_to_natInfinite :
    phase3NatInfiniteUniformSpectralBoundScaffold.toContinuumLiftObligations
        natInfiniteOsterwalderSchraderReconstruction
        natInfiniteWightmanLimitCertificate =
      natInfiniteContinuumLiftObligations :=
  rfl

end