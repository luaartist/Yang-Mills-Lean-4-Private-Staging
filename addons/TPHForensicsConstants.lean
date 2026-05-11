import Mathlib
/-!
# TPH Forensics Constants

Particle census counts, PDG reference masses, and numerical outputs from
GPU-eigenvalue matching runs, recorded as compiler-checkable finite data.
-/

namespace TPHForensicsConstants

inductive ParticleClass where
  | electronPositron
  | downQuark
  | upQuark
  | gluon
  | photon
  | downAntiquarkOther
  | upAntiquarkOther
  | gravitonOtherLowercase
  | gravitonOtherUppercase
  | muon
  | strangeQuark
  | pion
  | strangeAntiquarkOther
  | neutralPionOther
  | protonOther
  deriving DecidableEq, Repr

def ParticleClass.label : ParticleClass → String
  | .electronPositron => "Electron/Positron"
  | .downQuark => "Down Quark (d)"
  | .upQuark => "Up Quark (u)"
  | .gluon => "Gluon"
  | .photon => "Photon"
  | .downAntiquarkOther => "Other (down antiquark)"
  | .upAntiquarkOther => "Other (up antiquark)"
  | .gravitonOtherLowercase => "Other (graviton)"
  | .gravitonOtherUppercase => "Other (Graviton)"
  | .muon => "Muon"
  | .strangeQuark => "Strange Quark (s)"
  | .pion => "Pion"
  | .strangeAntiquarkOther => "Other (strange antiquark)"
  | .neutralPionOther => "Other (π0)"
  | .protonOther => "Other (p)"

def tphParticleCensus : ParticleClass → ℕ
  | .electronPositron => 576
  | .downQuark => 435
  | .upQuark => 432
  | .gluon => 288
  | .photon => 288
  | .downAntiquarkOther => 145
  | .upAntiquarkOther => 144
  | .gravitonOtherLowercase => 144
  | .gravitonOtherUppercase => 144
  | .muon => 36
  | .strangeQuark => 33
  | .pion => 18
  | .strangeAntiquarkOther => 11
  | .neutralPionOther => 6
  | .protonOther => 6

def epoch2ParticleCensus : ParticleClass → ℕ
  | .electronPositron => 2280
  | .downQuark => 1710
  | .upQuark => 1710
  | .gluon => 1140
  | .photon => 1140
  | .downAntiquarkOther => 570
  | .upAntiquarkOther => 570
  | .gravitonOtherLowercase => 570
  | .gravitonOtherUppercase => 570
  | .muon => 36
  | .strangeQuark => 33
  | .pion => 24
  | .strangeAntiquarkOther => 11
  | .neutralPionOther => 8
  | .protonOther => 8

def tphParticleCensusTotal : ℕ := 2706
def epoch2TrackedParticleCensusTotal : ℕ := 10380
def epoch2UntrackedParticleCensusTotal : ℕ := 162
def totalMatches : ℕ := 13248
def rawGpuMatchesRecordCount : ℕ := 13248
def tphModel4Matches : ℕ := 2706
def epoch2Model5Matches : ℕ := 10542
def interactionMatrixMatches : ℕ := 0
def upQuarkMatches : ℕ := 432
def epoch2UpQuarkMatches : ℕ := 1710
noncomputable def toleranceUsedGeV : ℝ := 0.05
noncomputable def upQuarkPdgMassGeVFromRun : ℝ := 0.0022
noncomputable def downQuarkPdgMassGeVFromRun : ℝ := 0.0047

noncomputable def pdgUpQuarkMassMeV : ℝ := 2.2
noncomputable def pdgDownQuarkMassMeV : ℝ := 4.7
noncomputable def pdgElectronMassMeV : ℝ := 0.5109989461
noncomputable def pdgPositronMassMeV : ℝ := 0.5109989461
noncomputable def pdgGluonMassMeV : ℝ := 0.0
noncomputable def pdgPhotonMassMeV : ℝ := 0.0
noncomputable def pdgMuonMassMeV : ℝ := 105.6583745
noncomputable def pdgStrangeQuarkMassMeV : ℝ := 95.0

noncomputable def pdgUpQuarkMassGeV : ℝ := pdgUpQuarkMassMeV / 1000
noncomputable def pdgDownQuarkMassGeV : ℝ := pdgDownQuarkMassMeV / 1000
noncomputable def pdgElectronMassGeV : ℝ := pdgElectronMassMeV / 1000
noncomputable def pdgPositronMassGeV : ℝ := pdgPositronMassMeV / 1000
noncomputable def pdgGluonMassGeV : ℝ := pdgGluonMassMeV / 1000
noncomputable def pdgPhotonMassGeV : ℝ := pdgPhotonMassMeV / 1000
noncomputable def pdgMuonMassGeV : ℝ := pdgMuonMassMeV / 1000
noncomputable def pdgStrangeQuarkMassGeV : ℝ := pdgStrangeQuarkMassMeV / 1000

noncomputable def matchQualityFromDelta (delta tolerance : ℝ) : ℝ :=
  1 - delta / tolerance

def topFirstAppearanceRank : ℕ := 1
noncomputable def topFirstAppearanceMatchQuality : ℝ := 0.997638005241803
noncomputable def topFirstAppearanceDeltaGeV : ℝ := 0.00011809973790985039
noncomputable def topFirstAppearanceGapValueGeV : ℝ := 0.004818099737909851

def upQuarkFirstAppearanceRank : ℕ := 117
noncomputable def upQuarkFirstAppearanceMatchQuality : ℝ := 0.947638005241803
noncomputable def upQuarkFirstAppearanceDeltaGeV : ℝ := 0.0026180997379098504
noncomputable def upQuarkFirstAppearanceGapValueGeV : ℝ := 0.004818099737909851

def downQuarkFirstAppearanceRank : ℕ := 2
noncomputable def downQuarkFirstAppearanceMatchQuality : ℝ := 0.997638005241803
noncomputable def downQuarkFirstAppearanceDeltaGeV : ℝ := 0.00011809973790985039
noncomputable def downQuarkFirstAppearanceGapValueGeV : ℝ := 0.004818099737909851

def epoch2DownQuarkFirstAppearanceRank : ℕ := 2
noncomputable def epoch2DownQuarkFirstAppearanceMatchQuality : ℝ := 0.9997324070015722
noncomputable def epoch2DownQuarkFirstAppearanceDeltaGeV : ℝ := 1.337964992139274e-05
noncomputable def epoch2DownQuarkFirstAppearanceGapValueGeV : ℝ := 0.0046866203500786074

def epoch2UpQuarkFirstAppearanceRank : ℕ := 193
noncomputable def epoch2UpQuarkFirstAppearanceMatchQuality : ℝ := 0.9914009926798668
noncomputable def epoch2UpQuarkFirstAppearanceDeltaGeV : ℝ := 0.0004299503660066613
noncomputable def epoch2UpQuarkFirstAppearanceGapValueGeV : ℝ := 0.0026299503660066614

def epoch2KaonFirstAppearanceRank : ℕ := 710
noncomputable def epoch2KaonFirstAppearanceMatchQuality : ℝ := 0.9699667434331463
noncomputable def epoch2KaonFirstAppearanceDeltaGeV : ℝ := 0.001501662828342687
noncomputable def epoch2KaonFirstAppearanceGapValueGeV : ℝ := 0.4961093371716573

def epoch2MuonFirstAppearanceRank : ℕ := 2083
noncomputable def epoch2MuonFirstAppearanceMatchQuality : ℝ := 0.9211678868076589
noncomputable def epoch2MuonFirstAppearanceDeltaGeV : ℝ := 0.003941605659617056
noncomputable def epoch2MuonFirstAppearanceGapValueGeV : ℝ := 0.10171676884038294

def e6MultipletTotalMatches : ℕ := 13248
def e6MultipletClassCount : ℕ := 27
def e6MultipletHighCount : ℕ := 491
def e6MultipletLowCount : ℕ := 490
def e6MultipletHighClassCount : ℕ := 18
def e6MultipletLowClassCount : ℕ := 9

def e6CubedDimension : ℕ := 19683
noncomputable def e6CubedPrimaryGapGeV : ℝ := 0.458143092664443

def phase2TphScalarSpinCount : ℕ := 5720
def phase2TphFermionSpinCount : ℕ := 4
def phase2Epoch2ScalarSpinCount : ℕ := 127596
def phase2Epoch2FermionSpinCount : ℕ := 21
def phase2InteractionScaledMatchesFound : ℕ := 13721
noncomputable def phase2InteractionScaleFactorGeV : ℝ := 6.8475600000000005

def phase2InteractionTopEigenvalueIndex : ℕ := 155
noncomputable def phase2InteractionTopMatchQuality : ℝ := 0.9998489241915678
noncomputable def phase2InteractionTopDeltaGeV : ℝ := 7.553790421610529e-06

def tphRecipeCount : ℕ := 9
noncomputable def tphRecipeProtonMatchQuality : ℝ := 0.78754485711288
noncomputable def tphRecipeProtonBestGapMeV : ℝ := 1000.622757144356
noncomputable def tphRecipeProtonDeltaMeV : ℝ := 10.622757144356001
noncomputable def tphRecipeNeutronMatchQuality : ℝ := 0.78754485711288
noncomputable def tphRecipeNeutronBestGapMeV : ℝ := 1000.622757144356
noncomputable def tphRecipeNeutronDeltaMeV : ℝ := 10.622757144356001
noncomputable def tphRecipePionPlusMatchQuality : ℝ := 0.8124079121765868
noncomputable def tphRecipePionPlusBestGapMeV : ℝ := 148.94960439117065
noncomputable def tphRecipePionPlusDeltaMeV : ℝ := 9.379604391170659
noncomputable def tphRecipeKaonPlusMatchQuality : ℝ := 0.37057655908706466
noncomputable def tphRecipeKaonPlusBestGapMeV : ℝ := 525.1481720456468
noncomputable def tphRecipeKaonPlusDeltaMeV : ℝ := 31.471172045646767
noncomputable def tphRecipeRhoMatchQuality : ℝ := 0
noncomputable def tphRecipeRhoBestGapMeV : ℝ := 710.4873630158863
noncomputable def tphRecipeRhoDeltaMeV : ℝ := 50.48736301588633
noncomputable def tphRecipeOmegaMatchQuality : ℝ := 0
noncomputable def tphRecipeOmegaBestGapMeV : ℝ := 1445.4706808554647
noncomputable def tphRecipeOmegaDeltaMeV : ℝ := 54.52931914453529
noncomputable def tphRecipeLambdaMatchQuality : ℝ := 0.6892220924184584
noncomputable def tphRecipeLambdaBestGapMeV : ℝ := 1175.538895379077
noncomputable def tphRecipeLambdaDeltaMeV : ℝ := 15.538895379077076
noncomputable def tphRecipeJPsiMatchQuality : ℝ := 0.5668473662653923
noncomputable def tphRecipeJPsiBestGapMeV : ℝ := 3121.6576316867304
noncomputable def tphRecipeJPsiDeltaMeV : ℝ := 21.657631686730383
noncomputable def tphRecipeUpsilonMatchQuality : ℝ := 0
noncomputable def tphRecipeUpsilonBestGapMeV : ℝ := 9714.8468805525
noncomputable def tphRecipeUpsilonDeltaMeV : ℝ := 254.54688055250153

def epoch2RecipeCount : ℕ := 9
noncomputable def epoch2RecipeProtonMatchQuality : ℝ := 0.7504806118879059
noncomputable def epoch2RecipeProtonBestGapMeV : ℝ := 977.5240305943953
noncomputable def epoch2RecipeProtonDeltaMeV : ℝ := 12.475969405604701
noncomputable def epoch2RecipeNeutronMatchQuality : ℝ := 0.7504806118879059
noncomputable def epoch2RecipeNeutronBestGapMeV : ℝ := 977.5240305943953
noncomputable def epoch2RecipeNeutronDeltaMeV : ℝ := 12.475969405604701
noncomputable def epoch2RecipePionPlusMatchQuality : ℝ := 0.8278865542335552
noncomputable def epoch2RecipePionPlusBestGapMeV : ℝ := 668.6056722883222
noncomputable def epoch2RecipePionPlusDeltaMeV : ℝ := 8.60567228832224
noncomputable def epoch2RecipeKaonPlusMatchQuality : ℝ := 0.951353256566855
noncomputable def epoch2RecipeKaonPlusBestGapMeV : ℝ := 496.1093371716573
noncomputable def epoch2RecipeKaonPlusDeltaMeV : ℝ := 2.4323371716572524
noncomputable def epoch2RecipeRhoMatchQuality : ℝ := 0.8278865542335552
noncomputable def epoch2RecipeRhoBestGapMeV : ℝ := 668.6056722883222
noncomputable def epoch2RecipeRhoDeltaMeV : ℝ := 8.60567228832224
noncomputable def epoch2RecipeOmegaMatchQuality : ℝ := 0.7146986864208884
noncomputable def epoch2RecipeOmegaBestGapMeV : ℝ := 1514.2650656789556
noncomputable def epoch2RecipeOmegaDeltaMeV : ℝ := 14.26506567895558
noncomputable def epoch2RecipeLambdaMatchQuality : ℝ := 0.9458357962037554
noncomputable def epoch2RecipeLambdaBestGapMeV : ℝ := 1157.2917898101878
noncomputable def epoch2RecipeLambdaDeltaMeV : ℝ := 2.7082101898122346
noncomputable def epoch2RecipeJPsiMatchQuality : ℝ := 0.9725290504538862
noncomputable def epoch2RecipeJPsiBestGapMeV : ℝ := 3098.6264525226943
noncomputable def epoch2RecipeJPsiDeltaMeV : ℝ := 1.3735474773056922
noncomputable def epoch2RecipeUpsilonMatchQuality : ℝ := 0.9922400138264493
noncomputable def epoch2RecipeUpsilonBestGapMeV : ℝ := 9459.612000691322
noncomputable def epoch2RecipeUpsilonDeltaMeV : ℝ := 0.38799930867753574

theorem tphParticleCensus_sum :
    tphParticleCensus .electronPositron +
      tphParticleCensus .downQuark +
      tphParticleCensus .upQuark +
      tphParticleCensus .gluon +
      tphParticleCensus .photon +
      tphParticleCensus .downAntiquarkOther +
      tphParticleCensus .upAntiquarkOther +
      tphParticleCensus .gravitonOtherLowercase +
      tphParticleCensus .gravitonOtherUppercase +
      tphParticleCensus .muon +
      tphParticleCensus .strangeQuark +
      tphParticleCensus .pion +
      tphParticleCensus .strangeAntiquarkOther +
      tphParticleCensus .neutralPionOther +
      tphParticleCensus .protonOther = tphParticleCensusTotal := by
  norm_num [tphParticleCensus, tphParticleCensusTotal]

theorem epoch2TrackedParticleCensus_sum :
    epoch2ParticleCensus .electronPositron +
      epoch2ParticleCensus .downQuark +
      epoch2ParticleCensus .upQuark +
      epoch2ParticleCensus .gluon +
      epoch2ParticleCensus .photon +
      epoch2ParticleCensus .downAntiquarkOther +
      epoch2ParticleCensus .upAntiquarkOther +
      epoch2ParticleCensus .gravitonOtherLowercase +
      epoch2ParticleCensus .gravitonOtherUppercase +
      epoch2ParticleCensus .muon +
      epoch2ParticleCensus .strangeQuark +
      epoch2ParticleCensus .pion +
      epoch2ParticleCensus .strangeAntiquarkOther +
      epoch2ParticleCensus .neutralPionOther +
      epoch2ParticleCensus .protonOther = epoch2TrackedParticleCensusTotal := by
  norm_num [epoch2ParticleCensus, epoch2TrackedParticleCensusTotal]

theorem epoch2TrackedParticleCensus_partition :
    epoch2TrackedParticleCensusTotal + epoch2UntrackedParticleCensusTotal = epoch2Model5Matches := by
  norm_num [epoch2TrackedParticleCensusTotal, epoch2UntrackedParticleCensusTotal, epoch2Model5Matches]

theorem tphParticleCensus_total_eq_model4_matches :
    tphParticleCensusTotal = tphModel4Matches := by
  norm_num [tphParticleCensusTotal, tphModel4Matches]

theorem totalMatches_partition :
    totalMatches = tphModel4Matches + epoch2Model5Matches + interactionMatrixMatches := by
  norm_num [totalMatches, tphModel4Matches, epoch2Model5Matches, interactionMatrixMatches]

theorem rawGpuMatchesRecordCount_eq_totalMatches :
    rawGpuMatchesRecordCount = totalMatches := by
  norm_num [rawGpuMatchesRecordCount, totalMatches]

theorem interactionMatrixMatches_zero :
    interactionMatrixMatches = 0 := by
  norm_num [interactionMatrixMatches]

theorem pdgUpQuarkGeV_matches_run :
    pdgUpQuarkMassGeV = upQuarkPdgMassGeVFromRun := by
  norm_num [pdgUpQuarkMassGeV, pdgUpQuarkMassMeV, upQuarkPdgMassGeVFromRun]

theorem pdgDownQuarkGeV_matches_run :
    pdgDownQuarkMassGeV = downQuarkPdgMassGeVFromRun := by
  norm_num [pdgDownQuarkMassGeV, pdgDownQuarkMassMeV, downQuarkPdgMassGeVFromRun]

theorem topFirstAppearance_rank_one :
    topFirstAppearanceRank = 1 := by
  norm_num [topFirstAppearanceRank]

theorem upQuarkAppearsAfterDownSector :
    downQuarkFirstAppearanceRank < upQuarkFirstAppearanceRank := by
  norm_num [downQuarkFirstAppearanceRank, upQuarkFirstAppearanceRank]

theorem epoch2DownQuarkAppearsBeforeUpQuark :
    epoch2DownQuarkFirstAppearanceRank < epoch2UpQuarkFirstAppearanceRank := by
  norm_num [epoch2DownQuarkFirstAppearanceRank, epoch2UpQuarkFirstAppearanceRank]

theorem e6MultipletCountsPartitionTotal :
    e6MultipletTotalMatches = e6MultipletHighClassCount * e6MultipletHighCount +
      e6MultipletLowClassCount * e6MultipletLowCount := by
  norm_num [e6MultipletTotalMatches, e6MultipletHighClassCount, e6MultipletHighCount,
    e6MultipletLowClassCount, e6MultipletLowCount]

theorem e6MultipletTotalMatches_eq_totalMatches :
    e6MultipletTotalMatches = totalMatches := by
  norm_num [e6MultipletTotalMatches, totalMatches]

theorem e6CubedDimension_eq_19683 :
    e6CubedDimension = 19683 := by
  norm_num [e6CubedDimension]

theorem e6CubedPrimaryGap_positive :
    0 < e6CubedPrimaryGapGeV := by
  norm_num [e6CubedPrimaryGapGeV]

theorem phase2Epoch2SpinCensus_exceeds_tphSpinCensus :
    phase2TphScalarSpinCount + phase2TphFermionSpinCount <
      phase2Epoch2ScalarSpinCount + phase2Epoch2FermionSpinCount := by
  norm_num [phase2TphScalarSpinCount, phase2TphFermionSpinCount,
    phase2Epoch2ScalarSpinCount, phase2Epoch2FermionSpinCount]

theorem epoch2RecipeKaonPlusImprovesTph :
    tphRecipeKaonPlusMatchQuality < epoch2RecipeKaonPlusMatchQuality := by
  norm_num [tphRecipeKaonPlusMatchQuality, epoch2RecipeKaonPlusMatchQuality]

theorem epoch2RecipeJPsiImprovesTph :
    tphRecipeJPsiMatchQuality < epoch2RecipeJPsiMatchQuality := by
  norm_num [tphRecipeJPsiMatchQuality, epoch2RecipeJPsiMatchQuality]

theorem epoch2RecipeUpsilonImprovesTph :
    tphRecipeUpsilonMatchQuality < epoch2RecipeUpsilonMatchQuality := by
  norm_num [tphRecipeUpsilonMatchQuality, epoch2RecipeUpsilonMatchQuality]

theorem coreGaugeAndMatterCensusNonzero :
    0 < tphParticleCensus .electronPositron ∧
    0 < tphParticleCensus .downQuark ∧
    0 < tphParticleCensus .upQuark ∧
    0 < tphParticleCensus .gluon ∧
    0 < tphParticleCensus .photon := by
  norm_num [tphParticleCensus]

theorem gaugeBosonPdgMassesZero :
    pdgGluonMassGeV = 0 ∧ pdgPhotonMassGeV = 0 := by
  norm_num [pdgGluonMassGeV, pdgPhotonMassGeV, pdgGluonMassMeV, pdgPhotonMassMeV]

end TPHForensicsConstants
