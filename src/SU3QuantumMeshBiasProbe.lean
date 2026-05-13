import SU3WeightBiasCompass

namespace SU3QuantumMeshBiasProbe

/-!
# SU(3) Quantum-Mesh Bias Probe

This module records a typed extraction surface for a sampled quantum-mesh layer.
It does not assert that any particular flavor index is distinguished.  The role
of the record is only to keep the tensor-derived 729-state arrays and their
eight-channel fold in the existing SU(3) bias types.

The extracted arrays still live in finite real vector spaces such as
`Fin 729 → ℝ`; images or sampled tensor trajectories do not by themselves prove
that these arrays are points of the SU(3) manifold.  A later, separate decoder
would have to produce an element of `SU3` (that is,
`Matrix.specialUnitaryGroup (Fin 3) ℂ`) or a smooth map into such elements.
Once a value has type `SU3`, the unitary and determinant equations are inherited
from the subtype definition; the remaining Mathlib gap is the smooth manifold /
Lie-group structure for that subtype, not this tensor extraction record.
-/

/--
Typed extraction record for one quantum-mesh tensor layer.

The fields are intended to be populated by an external tensor reader:
* `gateFlavor`: the raw `gate/bias.npy` vector.
* `gateEnergy`: row-norm-squared data from `gate/weight.npy`.
* `mixerInput`: column-norm-squared data from `mixer/weight.npy`.
* `adjointFold`: an eight-channel fold of a chosen 729-state profile.

No physics classification is asserted here; this is only a typed bridge into
`SU3Bias` and `SU3WeightBiasCompass`.
-/
structure TensorExtractedBiasProfile where
  layer : Nat
  gateFlavor : SU3Bias.FlavorBias
  gateEnergy : SU3Bias.FlavorBias
  mixerInput : SU3Bias.FlavorBias
  adjointFold : SU3Bias.AdjointBias
  offset : ℝ

/-- Use the direct gate bias vector as the flavor component of a bias profile. -/
def TensorExtractedBiasProfile.toGateBiasProfile
    (P : TensorExtractedBiasProfile) : SU3Bias.BiasProfile where
  flavor := P.gateFlavor
  adjoint := P.adjointFold
  offset := P.offset

/-- Use the gate row-energy vector as the flavor component of a bias profile. -/
def TensorExtractedBiasProfile.toGateEnergyProfile
    (P : TensorExtractedBiasProfile) : SU3Bias.BiasProfile where
  flavor := P.gateEnergy
  adjoint := P.adjointFold
  offset := P.offset

/-- Use the mixer input-energy vector as the flavor component of a bias profile. -/
def TensorExtractedBiasProfile.toMixerInputProfile
    (P : TensorExtractedBiasProfile) : SU3Bias.BiasProfile where
  flavor := P.mixerInput
  adjoint := P.adjointFold
  offset := P.offset

/-- Anchor the direct gate bias extraction on an SU(3) weight-compass state. -/
def TensorExtractedBiasProfile.toCompassState
    (P : TensorExtractedBiasProfile) (anchor : SU3Weights.Weight) :
    SU3WeightBiasCompass.CompassState where
  anchor := anchor
  profile := P.toGateBiasProfile

end SU3QuantumMeshBiasProbe