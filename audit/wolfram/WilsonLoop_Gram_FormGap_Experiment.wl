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
  {phiAll, nRet, gramG, energyMat, transferMat, sInfo, tMat, rPhi, rTot, hWhite, tWhite,
   matA, matB, matD, deltaStr, mRem, normB,
   etaScalar, normMatrix, etaForm, certBound, trueMinEig,
   tFullNorm, tTargetBound, tRetCompressed, logCompressedGap, compressedHEigs, nonCommError},

  phiAll = Join[phiRet, phiComp]; (* rows = observable vectors in H_perp *)
  nRet = Length[phiRet];

  gramG = phiAll . Transpose[phiAll];
  energyMat = phiAll . hPhys . Transpose[phiAll];
  transferMat = phiAll . DiagonalMatrix[Exp[-tEuclid * Diagonal[hPhys]]] . Transpose[phiAll];

  sInfo = schurBlockWhiten[gramG, nRet];
  tMat = sInfo["TMatrix"];
  rPhi = sInfo["RetainedRank"];
  rTot = sInfo["PhysicalRank"];

  hWhite = 0.5 (Transpose[tMat] . energyMat . tMat + Transpose[Transpose[tMat] . energyMat . tMat]);
  tWhite = 0.5 (Transpose[tMat] . transferMat . tMat + Transpose[Transpose[tMat] . transferMat . tMat]);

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

  (* Transfer test on whitened sampled space *)
  tFullNorm = Max[Eigenvalues[tWhite]];
  tTargetBound = Exp[-tEuclid * trueMinEig];
  tRetCompressed = tWhite[[1 ;; rPhi, 1 ;; rPhi]];
  logCompressedGap = (-1.0 / tEuclid) * matLogPSD[tRetCompressed];
  nonCommError = Norm[logCompressedGap - matA, 2];
  compressedHEigs = Sort[Eigenvalues[0.5 (logCompressedGap + Transpose[logCompressedGap])]];

  <|
    "Stage" -> stageName,
    "TotalLabels" -> sInfo["LabelCount"],
    "GramPhysicalRank" -> rTot,
    "GramNullity" -> sInfo["NullityCount"],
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
    "CertifiedFormGap" -> certBound,
    "TrueSampledMinEig" -> trueMinEig,
    "BoundIsValidLowerBound" -> (certBound <= trueMinEig + 10^-12),
    "TransferNorm_t" -> tFullNorm,
    "ExpMinusTTrueGap" -> tTargetBound,
    "LogCompressionVsPHP_NormDiff" -> nonCommError,
    "MinApparentCompressedTransferRate" -> First[compressedHEigs]
  |>
];

RunWilsonGramFormGapExperiment[] := Module[
  {dimH = 36, energies, hPhys, rng,
   phiRetSingleShell, phiCompAngularOnly, phiCompExtendedLoops, phiCompTwoLoopGlueball,
   stage1, stage2, stage3},

  SeedRandom[20261120];
  (* Physical vacuum-orthogonal SU(3) lattice spectrum:
     - Mode 1..4: low-lying scalar/tensor glueball tower (0.68, 0.92, 1.15, 1.38)
       NOTE: Mode 1 (0.68) has strong overlap with extended 2x2 + separated 2-loop states
       and only partial overlap with 1x1 single-plaquette shell, testing falsification!
     - Modes 5..18: intermediate multi-plaquette / flux-tube excitations (1.65 .. 3.40)
     - Modes 19..36: high-energy UV / angular excitations (3.80 .. 8.50) *)
  energies = Join[
    {0.68, 0.92, 1.15, 1.38},
    Subdivide[1.65, 3.40, 13],
    Subdivide[3.80, 8.50, 17]
  ];
  hPhys = DiagonalMatrix[N[energies]];

  (* Retained single-shell 1x1 smeared plaquette channels:
     18 candidate loop observables spanning 10 independent physical directions
     (8 redundant gauge-equivalent / Mandelstam-dependent combinations -> Gram nullity = 8!),
     concentrated mainly on modes 2..14 + slight UV tail, missing part of extended Mode 1 *)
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
    (* 8 linear combinations modeling Z_9 / Mandelstam trace redundancies *)
    mix8 = Table[
      0.6 * base10[[Mod[j, 10] + 1]] - 0.4 * base10[[Mod[j + 3, 10] + 1]] + 0.2 * base10[[Mod[j + 6, 10] + 1]],
      {j, 1, 8}
    ];
    phiRetSingleShell = Join[base10, mix8];
  ];

  (* Stage 1 Complement: ONLY fine angular UV oscillations (modes 19..36) *)
  phiCompAngularOnly = Table[
    Normal[SparseArray[
      Table[m -> Cos[0.61 * j * (m - 18)] + 0.25 * Sin[0.43 * j * m], {m, 19, 36}],
      dimH]],
    {j, 1, 8}
  ];

  (* Stage 2 Complement: + Extended 1x2, 2x2, 2x3 Wilson loops probing intermediate + low modes *)
  phiCompExtendedLoops = Join[
    phiCompAngularOnly,
    Table[
      Normal[SparseArray[
        Join[
          {1 -> 0.28 * Cos[0.9 j], 2 -> 0.35 * Sin[0.8 j], 3 -> 0.40 * Cos[1.2 j]},
          Table[m -> 0.75 * Sin[0.53 * j * m], {m, 5, 22}]
        ], dimH]],
      {j, 1, 6}
    ]
  ];

  (* Stage 3 Complement: + Separated two-loop products W(gamma_1)W(gamma_2) - <W1><W2>
     strongly exposing the extended 0++ low-lying mode at E_1 = 0.68! *)
  phiCompTwoLoopGlueball = Join[
    phiCompExtendedLoops,
    Table[
      Normal[SparseArray[
        Join[
          {1 -> 0.95 * Cos[0.4 (j - 1)], 2 -> 0.30 * Sin[0.6 j], 4 -> 0.25 * Cos[0.5 j]},
          Table[m -> 0.25 * Cos[0.41 * j * m], {m, 6, 18}]
        ], dimH]],
      {j, 1, 4}
    ]
  ];

  stage1 = evaluateStage["Stage1_AngularOnlyComplement", phiRetSingleShell, phiCompAngularOnly, hPhys];
  stage2 = evaluateStage["Stage2_PlusExtendedRectLoops", phiRetSingleShell, phiCompExtendedLoops, hPhys];
  stage3 = evaluateStage["Stage3_PlusSeparatedLoopProducts", phiRetSingleShell, phiCompTwoLoopGlueball, hPhys];

  (* Also test an upgraded two-shell + 2x2 + separated-loop RETAINED basis against the full complement *)
  Block[{phiRetUpgraded, stageUpgraded},
    phiRetUpgraded = Join[phiRetSingleShell, phiCompTwoLoopGlueball[[9 ;; 18]]];
    stageUpgraded = evaluateStage["UpgradedRetained_MultiLoopSpan", phiRetUpgraded, Join[phiCompAngularOnly, phiCompExtendedLoops[[9 ;; 12]]], hPhys];
    <|
      "TruePhysicalLowestGap" -> First[energies],
      "Stage1_AngularOnly" -> stage1,
      "Stage2_ExtendedRectLoops" -> stage2,
      "Stage3_SeparatedLoopProducts" -> stage3,
      "Stage4_UpgradedMultiLoopRetained" -> stageUpgraded
    |>
  ]
];

End[];
EndPackage[];
