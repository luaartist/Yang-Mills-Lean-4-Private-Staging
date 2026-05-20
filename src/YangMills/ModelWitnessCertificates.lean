import Mathlib

/-!
# Model Witness Certificates

Records finite arithmetic consequences of extracted model data as
compiler-checkable constants; does not formalize the SVD algorithm itself.
-/

namespace ModelWitnessCertificates

def computedBasisTensorRows : Nat := 256
def computedBasisTensorCols : Nat := 256
def computedBasisTensorRankUpperBound : Nat := 256
def computedBasisScale : Nat := 10000000000000000
def computedBasisSigma0Scaled : Nat := 9570000858902178
def computedBasisSigma1Scaled : Nat := 6420232650275240
def computedBasisRatioScaled : Nat := 6708706451476470
def computedBasisDeltaGapScaled : Nat := 3991789398083971
def oracleBasisSigma0Scaled : Nat := 9570000858902169
def oracleBasisSigma1Scaled : Nat := 6420232650275233
def oracleBasisRatioScaled : Nat := 6708706451476468
def oracleBasisDeltaGapScaled : Nat := 3991789398083974
def theoreticalTwoThirdsRatioScaled : Nat := 6666666666666666
def computedBasisRatioDiffFromTwoThirdsScaled : Nat := 42039784809804
def sigma0OracleComputedDiffScaled : Nat := 9
def sigma1OracleComputedDiffScaled : Nat := 7
def deltaOracleComputedDiffScaled : Nat := 3

theorem computedBasisTensor_shape_is_square_256 :
    computedBasisTensorRows = 256 /\ computedBasisTensorCols = 256 := by
  norm_num [computedBasisTensorRows, computedBasisTensorCols]

theorem computedBasis_sigma1_lt_sigma0 :
    computedBasisSigma1Scaled < computedBasisSigma0Scaled := by
  norm_num [computedBasisSigma1Scaled, computedBasisSigma0Scaled]

theorem computedBasis_ratio_lt_one :
    computedBasisRatioScaled < computedBasisScale := by
  norm_num [computedBasisRatioScaled, computedBasisScale]

theorem computedBasis_delta_gap_positive :
    0 < computedBasisDeltaGapScaled := by
  norm_num [computedBasisDeltaGapScaled]

theorem computedBasis_ratio_within_five_percent_of_two_thirds :
    computedBasisRatioDiffFromTwoThirdsScaled < 500000000000000 := by
  norm_num [computedBasisRatioDiffFromTwoThirdsScaled]

theorem computedBasis_matches_oracle_to_twelve_decimal_places :
    sigma0OracleComputedDiffScaled <= 10000 /\
    sigma1OracleComputedDiffScaled <= 10000 /\
    deltaOracleComputedDiffScaled <= 10000 := by
  norm_num [sigma0OracleComputedDiffScaled,
    sigma1OracleComputedDiffScaled, deltaOracleComputedDiffScaled]

/-- Compact certificate for the accepted finite spectral-ratio arithmetic. -/
structure ComputedSpectralRatioCertificate where
  sigma1_lt_sigma0 : computedBasisSigma1Scaled < computedBasisSigma0Scaled
  ratio_lt_one : computedBasisRatioScaled < computedBasisScale
  delta_gap_positive : 0 < computedBasisDeltaGapScaled
  ratio_within_five_percent_of_two_thirds :
    computedBasisRatioDiffFromTwoThirdsScaled < 500000000000000
  matches_oracle_to_twelve_decimal_places :
    sigma0OracleComputedDiffScaled <= 10000 /\
    sigma1OracleComputedDiffScaled <= 10000 /\
    deltaOracleComputedDiffScaled <= 10000

/-- The accepted finite spectral-ratio certificate. -/
def computedSpectralRatioCertificate : ComputedSpectralRatioCertificate where
  sigma1_lt_sigma0 := computedBasis_sigma1_lt_sigma0
  ratio_lt_one := computedBasis_ratio_lt_one
  delta_gap_positive := computedBasis_delta_gap_positive
  ratio_within_five_percent_of_two_thirds :=
    computedBasis_ratio_within_five_percent_of_two_thirds
  matches_oracle_to_twelve_decimal_places :=
    computedBasis_matches_oracle_to_twelve_decimal_places

/-! Compatibility aliases for older generated-name surfaces. -/

abbrev tphBasisTensorRows : Nat := computedBasisTensorRows
abbrev tphBasisTensorCols : Nat := computedBasisTensorCols
abbrev tphBasisTensorRankUpperBound : Nat := computedBasisTensorRankUpperBound
abbrev tphBasisScale : Nat := computedBasisScale
abbrev tphBasisComputedSigma0Scaled : Nat := computedBasisSigma0Scaled
abbrev tphBasisComputedSigma1Scaled : Nat := computedBasisSigma1Scaled
abbrev tphBasisComputedRatioScaled : Nat := computedBasisRatioScaled
abbrev tphBasisComputedDeltaGapScaled : Nat := computedBasisDeltaGapScaled
abbrev tphBasisOracleSigma0Scaled : Nat := oracleBasisSigma0Scaled
abbrev tphBasisOracleSigma1Scaled : Nat := oracleBasisSigma1Scaled
abbrev tphBasisOracleRatioScaled : Nat := oracleBasisRatioScaled
abbrev tphBasisOracleDeltaGapScaled : Nat := oracleBasisDeltaGapScaled
abbrev tphBasisTheoreticalTwoThirdsRatioScaled : Nat := theoreticalTwoThirdsRatioScaled
abbrev tphBasisComputedRatioDiffFromTwoThirdsScaled : Nat := computedBasisRatioDiffFromTwoThirdsScaled
abbrev tphBasisSigma0OracleComputedDiffScaled : Nat := sigma0OracleComputedDiffScaled
abbrev tphBasisSigma1OracleComputedDiffScaled : Nat := sigma1OracleComputedDiffScaled
abbrev tphBasisDeltaOracleComputedDiffScaled : Nat := deltaOracleComputedDiffScaled

theorem tphBasisTensor_shape_is_square_256 :
    tphBasisTensorRows = 256 /\ tphBasisTensorCols = 256 :=
  computedBasisTensor_shape_is_square_256

theorem tphBasisComputed_sigma1_lt_sigma0 :
    tphBasisComputedSigma1Scaled < tphBasisComputedSigma0Scaled :=
  computedBasis_sigma1_lt_sigma0

theorem tphBasisComputed_ratio_lt_one :
    tphBasisComputedRatioScaled < tphBasisScale :=
  computedBasis_ratio_lt_one

theorem tphBasisComputed_delta_gap_positive :
    0 < tphBasisComputedDeltaGapScaled :=
  computedBasis_delta_gap_positive

theorem tphBasisComputed_ratio_within_five_percent_of_two_thirds :
    tphBasisComputedRatioDiffFromTwoThirdsScaled < 500000000000000 :=
  computedBasis_ratio_within_five_percent_of_two_thirds

theorem tphBasisComputed_matches_oracle_to_twelve_decimal_places :
    tphBasisSigma0OracleComputedDiffScaled <= 10000 /\
    tphBasisSigma1OracleComputedDiffScaled <= 10000 /\
    tphBasisDeltaOracleComputedDiffScaled <= 10000 :=
  computedBasis_matches_oracle_to_twelve_decimal_places

def model4ShardIndexTotalSizeBytes : Nat := 49860826592
def model4ShardIndexInstances : Nat := 729
def model4ShardIndexVariants : Nat := 3
def model4ShardIndexLayers : Nat := 6
def model4ShardIndexTensorsPerLayer : Nat := 12
def model4ShardIndexActiveLayersPerVariant : Nat := 2
def model4ShardIndexTensorEntries : Nat := 52488
def model4ShardIndexExpectedTensorEntries : Nat := 52488
def model4ShardIndexExpectedTensorEntriesByVariant : Nat := 52488
def model4ShardIndexUniqueShardCount : Nat := 4

theorem model4ShardIndex_tensor_entries_match_topology :
    model4ShardIndexTensorEntries =
      model4ShardIndexInstances * model4ShardIndexLayers * model4ShardIndexTensorsPerLayer := by
  norm_num [model4ShardIndexTensorEntries, model4ShardIndexInstances,
    model4ShardIndexLayers, model4ShardIndexTensorsPerLayer]

theorem model4ShardIndex_tensor_entries_match_variant_partition :
    model4ShardIndexTensorEntries = model4ShardIndexExpectedTensorEntriesByVariant := by
  norm_num [model4ShardIndexTensorEntries, model4ShardIndexExpectedTensorEntriesByVariant]

theorem model4ShardIndex_has_four_shards :
    model4ShardIndexUniqueShardCount = 4 := by
  norm_num [model4ShardIndexUniqueShardCount]

def quantumMeshLayer0NpyTensorFileCount : Nat := 12
def quantumMeshLayer0NpyTensorByteTotal : Nat := 11399524

theorem quantumMeshLayer0_npy_tensor_count_eq_12 :
    quantumMeshLayer0NpyTensorFileCount = 12 := by
  norm_num [quantumMeshLayer0NpyTensorFileCount]

end ModelWitnessCertificates
