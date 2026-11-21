(* ::Package:: *)
(* WilsonLoop_Gram_FormGap_Experiment.wl
   Synthetic 36-Mode Illustrative Companion to WilsonLoopGramFormGapBridge.lean
   (Gram Nullity Deduplication, Block-Upper-Triangular Schur Whitening, and
    Non-Commutativity of Log-Transfer Compression vs. Quadratic Form Projection).

   NOTE: This Wolfram script uses a controlled 36-mode synthetic spectrum to illustrate
   singular-G Moore-Penrose whitening, Kato-Schur form bounds, and -Log[P e^(-t H) P]/t != P H P.
   For the genuine first-principles SU(3) Haar + Kogut-Susskind zero-momentum A1++ lattice audit
   (with exact Gell-Mann Casimir / Weingarten contractions on 3^3), see:
     audit/su3_zero_momentum_projection_audit.py

   Whitening Guardrail (Block-Upper-Triangular Schur Transform T):
     Orthonormalizes retained channels Phi FIRST (W_Phi), then projects out U U^T from
     challenge channels Psi via Schur complement G_Schur = G_PsiPsi - G_PsiPhi W_Phi W_Phi^T G_PhiPsi:
       T = {{W_Phi, -W_Phi . W_Phi^T . G_PhiPsi . W_Psi},
            {  0  ,                W_Psi                }}
     Guarantees T^T G T = I_{r_Phi + r_Psi} with T_{21} = 0 so A = W_Phi^T K_PhiPhi W_Phi
     depends 100% exclusively on the retained loop bank Phi.
*)

BeginPackage["WilsonLoopGramFormGapExperiment`"];

RunWilsonGramFormGapExperiment::usage =
  "RunWilsonGramFormGapExperiment[] executes the 3-stage block-Cholesky Schur whitened Gram projector, Kato-Schur form-gap, and Euclidean transfer illustration.";

Begin["`Private`"];

(* Sequential Block-Upper-Triangular Schur Whitening on [Phi, Psi] *)
schurBlockWhiten[G_?MatrixQ, nRet_Integer, tol_: 10^-10] := Module[
  {nTot, nComp, gPP, gPQ, gQP, gQQ, valsP, vecsP, keepP, rPhi, wPhi, pPhiGram,
   gSchur, valsQ, vecsQ, keepQ, rPsi, wPsi, topRow, botRow, tMat, orthErr},
  nTot = Length[G];
  nComp = nTot - nRet;
  gPP = 0.5 (G[[1 ;; nRet, 1 ;; nRet]] + Transpose[G[[1 ;; nRet, 1 ;; nRet]]]);
  gPQ = G[[1 ;; nRet, nRet + 1 ;; nTot]];
  gQP = Transpose[gPQ];
  gQQ = 0.5 (G[[nRet + 1 ;; nTot, nRet + 1 ;; nTot]] + Transpose[G[[nRet + 1 ;; nTot, nRet + 1 ;; nTot]]]);

  {valsP, vecsP} = Eigensystem[N[gPP]];
  keepP = Flatten[Position[valsP, _?(# > tol &)]];
  rPhi = Length[keepP];
  (* Columns of wPhi are W_Phi: nRet x rPhi *)
  wPhi = Transpose[vecsP[[keepP]]] . DiagonalMatrix[1.0 / Sqrt[valsP[[keepP]]]];
  pPhiGram = wPhi . Transpose[wPhi];

  gSchur = 0.5 ((gQQ - gQP . pPhiGram . gPQ) + Transpose[gQQ - gQP . pPhiGram . gPQ]);
  {valsQ, vecsQ} = Eigensystem[N[gSchur]];
  keepQ = Flatten[Position[valsQ, _?(# > tol &)]];
  rPsi = Length[keepQ];
  wPsi = If[rPsi == 0,
    ConstantArray[0., {nComp, 0}],
    Transpose[vecsQ[[keepQ]]] . DiagonalMatrix[1.0 / Sqrt[valsQ[[keepQ]]]]
  ];

  topRow = Join[wPhi, -pPhiGram . gPQ . wPsi, 2];
  botRow = Join[ConstantArray[0., {nComp, rPhi}], wPsi, 2];
  tMat = Join[topRow, botRow, 1]; (* (nRet + nComp) x (rPhi + rPsi) *)
  orthErr = Max[Abs[Transpose[tMat] . G . tMat - IdentityMatrix[rPhi + rPsi]]];

  <|
    "LabelCount" -> nTot,
    "PhysicalRank" -> rPhi + rPsi,
    "NullityCount" -> nTot - (rPhi + rPsi),
    "RetainedRank" -> rPhi,
    "ComplementRank" -> rPsi,
    "TMatrix" -> tMat,
    "WhiteningOrthErr" -> orthErr
  |>
];

invSqrtPSD[M_?MatrixQ] := Module[{symM, vals, vecs},
  symM = 0.5 (M + Transpose[M]);
  {vals, vecs} = Eigensystem[symM];
  Transpose[vecs] . DiagonalMatrix[1.0 / Sqrt[Clip[vals, {10^-14, Infinity}]]] . vecs
];

matLogPSD[M_?MatrixQ] := Module[{symM, vals, vecs},
  symM = 0.5 (M + Transpose[M]);
  {vals, vecs} = Eigensystem[symM];
  Transpose[vecs] . DiagonalMatrix[Log[Clip[vals, {10^-15, Infinity}]]] . vecs
];

evaluateStage[stageName_String, phiRet_?MatrixQ, phiComp_?MatrixQ, hPhys_?DiagonalMatrixQ, tEuclid_: 0.5] := Module[
  {phiAll, nRet, gramG, energyMat, parentTransferMat, sInfo, tMat, rPhi, rTot, hWhite, tParentWhite, tJointWhite,
   matA, matB, matD, deltaStr, mRem, normB,
   etaScalar, normMatrix, etaForm, certBound, trueMinEig,
   tParentNorm, tJointNorm, tTargetBound, tParentRetComp, tJointRetComp,
   logParentComp, logJointComp, parentNonCommErr, jointNonCommErr, parentCompEigs, jointCompEigs},

  phiAll = Join[phiRet, phiComp]; (* rows = observable vectors in 36-mode synthetic parent space *)
  nRet = Length[phiRet];

  gramG = phiAll . Transpose[phiAll];
  energyMat = phiAll . hPhys . Transpose[phiAll];
  (* Parent 36-mode exponential compressed to trial space vs sampled joint-matrix exponential *)
  parentTransferMat = phiAll . DiagonalMatrix[Exp[-tEuclid * Diagonal[hPhys]]] . Transpose[phiAll];

  sInfo = schurBlockWhiten[gramG, nRet];
  tMat = sInfo["TMatrix"];
  rPhi = sInfo["RetainedRank"];
  rTot = sInfo["PhysicalRank"];

  hWhite = 0.5 (Transpose[tMat] . energyMat . tMat + Transpose[Transpose[tMat] . energyMat . tMat]);
  tParentWhite = 0.5 (Transpose[tMat] . parentTransferMat . tMat + Transpose[Transpose[tMat] . parentTransferMat . tMat]);
  tJointWhite = MatrixExp[-tEuclid * hWhite];

  matA = hWhite[[1 ;; rPhi, 1 ;; rPhi]];
  matB = hWhite[[1 ;; rPhi, rPhi + 1 ;; rTot]];
  matD = hWhite[[rPhi + 1 ;; rTot, rPhi + 1 ;; rTot]];

  deltaStr = Min[Eigenvalues[0.5 (matA + Transpose[matA])]];
  mRem = Min[Eigenvalues[0.5 (matD + Transpose[matD])]];
  normB = Max[SingularValueList[matB]];

  etaScalar = normB / Sqrt[deltaStr * mRem];
  normMatrix = invSqrtPSD[matA] . matB . invSqrtPSD[matD];
  etaForm = Max[SingularValueList[normMatrix]];

  certBound = If[etaForm < 1.0, (1.0 - etaForm) * Min[deltaStr, mRem], -Infinity];
  trueMinEig = Min[Eigenvalues[hWhite]];

  (* Explicitly separate 36-mode Parent Operator e^(-t H_parent) vs rTot-mode Joint Matrix e^(-t H_joint) *)
  tParentNorm = Max[Eigenvalues[tParentWhite]];
  tJointNorm = Max[Eigenvalues[0.5 (tJointWhite + Transpose[tJointWhite])]];
  tTargetBound = Exp[-tEuclid * trueMinEig];

  tParentRetComp = tParentWhite[[1 ;; rPhi, 1 ;; rPhi]];
  tJointRetComp = tJointWhite[[1 ;; rPhi, 1 ;; rPhi]];

  logParentComp = (-1.0 / tEuclid) * matLogPSD[tParentRetComp];
  logJointComp = (-1.0 / tEuclid) * matLogPSD[tJointRetComp];

  parentNonCommErr = Norm[logParentComp - matA, 2];
  jointNonCommErr = Norm[logJointComp - matA, 2];

  parentCompEigs = Sort[Eigenvalues[0.5 (logParentComp + Transpose[logParentComp])]];
  jointCompEigs = Sort[Eigenvalues[0.5 (logJointComp + Transpose[logJointComp])]];

  <|
    "Stage" -> stageName,
    "BenchmarkCategory" -> "Synthetic_36Mode_Spectral_Benchmark",
    "TotalLabels" -> sInfo["LabelCount"],
    "GramPhysicalRank" -> rTot,
    "SyntheticLinearRedundancyNullity" -> sInfo["NullityCount"],
    "RetainedRank" -> rPhi,
    "ComplementRank" -> sInfo["ComplementRank"],
    "WhiteningOrthErr" -> sInfo["WhiteningOrthErr"],
    "DeltaStr_MinEigA" -> deltaStr,
    "MRem_RitzFloorD" -> mRem,
    "OffDiagNormB" -> normB,
    "ScalarRatio_NormB_Over_SqrtDeltaM" -> etaScalar,
    "ScalarTestPasses" -> (etaScalar < 1.0),
    "ExactFormCoupling_Eta" -> etaForm,
    "FormTestPasses" -> (etaForm < 1.0),
    "CertifiedFormGap_OnJointSpace" -> certBound,
    "SampledJointMinEig" -> trueMinEig,
    "BoundIsValidLowerBound" -> (certBound <= trueMinEig + 10^-12),
    "ParentSpaceTransferNorm_t" -> tParentNorm,
    "JointMatrixTransferNorm_t" -> tJointNorm,
    "ExpMinusTSampledJointGap" -> tTargetBound,
    "ParentCompressedTransferEffectiveEnergy" -> First[parentCompEigs],
    "JointMatrixCompressedTransferEffectiveEnergy" -> First[jointCompEigs],
    "JointEffectiveEnergyGeJointGap" -> (First[jointCompEigs] >= trueMinEig - 10^-12),
    "ParentLogCompressionVsPHP_NormDiff" -> parentNonCommErr,
    "JointLogCompressionVsPHP_NormDiff" -> jointNonCommErr
  |>
];

RunWilsonGramFormGapExperiment[] := Module[
  {dimH = 36, energies, hPhys,
   phiRetSingleShell, phiCompHighModesOnly, phiCompIntermediateModes, phiCompPlantedLowMode,
   stage1, stage2, stage3},

  SeedRandom[20261120];
  (* Synthetic 36-mode positive spectrum (planted ground excitation at 0.68):
     Tests linear-algebraic diagnostics (Gram nullity deduplication, fixed-projector
     block-upper-triangular Schur whitening, Kato-Schur form bounds, and parent vs.
     joint compressed-transfer effective energy) cleanly separated from SU(3) physics. *)
  energies = Join[
    {0.68, 0.92, 1.15, 1.38},
    Subdivide[1.65, 3.40, 13],
    Subdivide[3.80, 8.50, 17]
  ];
  hPhys = DiagonalMatrix[N[energies]];

  (* Retained synthetic channel bank: 18 labels spanning 10 independent vectors + 8 planted linear combinations *)
  Block[{base10, mix8},
    base10 = Table[
      Normal[SparseArray[
        Join[
          {1 -> 0.32 * Sin[0.7 k], 2 -> 0.85 * Cos[0.5 k], 3 -> 0.70 * Sin[1.1 k], 4 -> 0.60 * Cos[1.3 k]},
          Table[m -> 0.45 * Cos[0.37 * k * m] / Sqrt[m - 3.], {m, 5, 16}],
          Table[m -> 0.18 * Sin[0.29 * k * m] / (m - 15.), {m, 19, 30}]
        ], dimH]],
      {k, 1, 10}
    ];
    mix8 = Table[
      0.6 * base10[[Mod[j, 10] + 1]] - 0.4 * base10[[Mod[j + 3, 10] + 1]] + 0.2 * base10[[Mod[j + 6, 10] + 1]],
      {j, 1, 8}
    ];
    phiRetSingleShell = Join[base10, mix8];
  ];

  (* Stage 1 Complement: high synthetic modes 19..36 *)
  phiCompHighModesOnly = Table[
    Normal[SparseArray[
      Table[m -> Cos[0.61 * j * (m - 18)] + 0.25 * Sin[0.43 * j * m], {m, 19, 36}],
      dimH]],
    {j, 1, 8}
  ];

  (* Stage 2 Complement: nested enlargement probing intermediate modes *)
  phiCompIntermediateModes = Join[
    phiCompHighModesOnly,
    Table[
      Normal[SparseArray[
        Join[
          {1 -> 0.28 * Cos[0.9 j], 2 -> 0.35 * Sin[0.8 j], 3 -> 0.40 * Cos[1.2 j]},
          Table[m -> 0.75 * Sin[0.53 * j * m], {m, 5, 22}]
        ], dimH]],
      {j, 1, 6}
    ]
  ];

  (* Stage 3 Complement: nested enlargement strongly overlapping planted Mode 1 (0.68) *)
  phiCompPlantedLowMode = Join[
    phiCompIntermediateModes,
    Table[
      Normal[SparseArray[
        Join[
          {1 -> 0.95 * Cos[0.4 (j - 1)], 2 -> 0.30 * Sin[0.6 j], 4 -> 0.25 * Cos[0.5 j]},
          Table[m -> 0.25 * Cos[0.41 * j * m], {m, 6, 18}]
        ], dimH]],
      {j, 1, 4}
    ]
  ];

  stage1 = evaluateStage["Stage1_HighSyntheticModes", phiRetSingleShell, phiCompHighModesOnly, hPhys];
  stage2 = evaluateStage["Stage2_NestedIntermediateModes", phiRetSingleShell, phiCompIntermediateModes, hPhys];
  stage3 = evaluateStage["Stage3_NestedPlantedLowMode", phiRetSingleShell, phiCompPlantedLowMode, hPhys];

  (* Stage 4: Reallocate part of the exact same 28-dimensional Stage-3 joint span into the retained bank *)
  Block[{phiRetUpgraded, stageUpgraded},
    phiRetUpgraded = Join[phiRetSingleShell, phiCompPlantedLowMode[[9 ;; 18]]];
    stageUpgraded = evaluateStage["Stage4_ReallocatedRetainedSpan", phiRetUpgraded, Join[phiCompHighModesOnly, phiCompIntermediateModes[[9 ;; 12]]], hPhys];
    <|
      "BenchmarkType" -> "Synthetic_36Mode_Spectral_Benchmark",
      "PlantedParentLowestMode" -> First[energies],
      "FixedProjectorDrift_Stages1To3" -> Max[Abs[{
        stage2["DeltaStr_MinEigA"] - stage1["DeltaStr_MinEigA"],
        stage3["DeltaStr_MinEigA"] - stage1["DeltaStr_MinEigA"]
      }]],
      "Stage1_HighModes" -> stage1,
      "Stage2_NestedIntermediate" -> stage2,
      "Stage3_NestedPlantedLowMode" -> stage3,
      "Stage4_ReallocatedRetainedSpan" -> stageUpgraded
    |>
  ]
];

End[];
EndPackage[];
