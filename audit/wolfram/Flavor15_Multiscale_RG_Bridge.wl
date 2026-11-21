(* ::Package:: *)
(* ========================================================================= *)
(* Flavor 15 Multi-Scale Radial Shell Renormalization & Q5 Witness Square    *)
(* ========================================================================= *)
(* Formalizes in Wolfram Language the four-arrow correspondence between:     *)
(*   1. Concentric Bessel-harmonic shells of Flavor 15 ([-3, 3]^2)           *)
(*   2. Four stacked coarse-to-fine block-spin RG grids (32->16->8->4->2x2)  *)
(*   3. Gaussian scale-space invariance of the 2x2 4-point center witness    *)
(*   4. Pinnacle-to-circumference sphere curvature blowup vs 5-layer TPH     *)
(*   5. Cross-scale resolvent (I - M_RG)^(-1) & 3-clone shadow-arm probing   *)
(* ========================================================================= *)

ClearAll["Flavor15RG`*"];
BeginPackage["Flavor15RG`"];

RunFlavor15MultiscaleAnalysis::usage =
  "RunFlavor15MultiscaleAnalysis[] executes symbolic and numerical multi-scale RG checks.";

RunNShellScalingAnalysis::usage =
  "RunNShellScalingAnalysis[nList] tests N-shell scaling (N = 4..128) across 4 RG regimes matching mrdouglasny/lgt ScaleTransfer.lean and OpenAI-YM-20261028 WilsonRegularity.running.";

Begin["`Private`"];

RunFlavor15MultiscaleAnalysis[] := Module[
  {
    kVal, flavorAmp, xZeroMax, yZeroMax, rRings, rMid4, shellEnergies, shellRatios,
    rawCentrifugal, renormCoupling, coords32, grid32, rgStep, grid16, grid8, grid4, grid2,
    gaussKernel, convVortex, gradVortex, criticalPts, effWidth, fourCenterValues,
    binary0110, binary1001, pPinnacle, rPinnacle, norm3D, directStretchGain,
    directLaplacianBlowup, perLayerTPHGain5, unrenormSteps, unrenormCumulative,
    rhoLocal, cUp, MrgTrue, bridgeGate, evalsTrue, spectralGapRG, crossScaleResponse,
    gTopDown, charPolyAt1, gCrit, q5Vertices, witness4, witnessSquareAdj,
    P3, activeOp, shadowMinusSync, shadowMinusRetarded, x, y, u, v, sigma, w, eps, m, b, n, alpha
  },

  (* 1. Flavor 15 radial-angular mode (m = 9 odd X-parity -> exact x = 0 nodal column) *)
  kVal = BesselJZero[1, 3] / 1.88;
  flavorAmp[px_, py_] := Module[{r = Sqrt[px^2 + py^2], th = ArcTan[px, py]},
    If[r < 10^-12, 0.0, 0.95 * Abs[Cos[9 * th] * BesselJ[1, kVal * r] * Exp[-0.32 * r]]]
  ];

  xZeroMax = Max[Table[flavorAmp[0.0, py], {py, -3.0, 3.0, 0.03}]];
  yZeroMax = Max[Table[flavorAmp[px, 0.0], {px, -3.0, 3.0, 0.03}]];

  (* Four concentric Bessel nodal shells -> Four stacked RG grids *)
  rRings = Prepend[Table[N[BesselJZero[1, idx] / kVal], {idx, 1, 4}], 0.0];
  rMid4 = Table[(rRings[[s]] + rRings[[s + 1]]) / 2.0, {s, 1, 4}];
  shellEnergies = Table[
    NIntegrate[r * (BesselJ[1, kVal * r] * Exp[-0.32 * r])^2, {r, rRings[[s]], rRings[[s + 1]]}],
    {s, 1, 4}
  ];
  shellRatios = Ratios[shellEnergies];

  (* Unrenormalized vs radius-renormalized angular curvature m^2 / r^2 *)
  rawCentrifugal = 9^2 / (rMid4^2);
  renormCoupling = rawCentrifugal * (rMid4^2 / rRings[[5]]^2);

  (* 2. Kadanoff 2x2 block-spin decimation: 32x32 -> 16x16 -> 8x8 -> 4x4 -> 2x2 witness square *)
  coords32 = Table[-3.0 + 6.0 * (i - 0.5) / 32, {i, 1, 32}];
  grid32 = Table[flavorAmp[px, py], {py, coords32}, {px, coords32}];
  rgStep[g_] := Map[Mean[Flatten[#]] &, Partition[g, {2, 2}], {2}];
  grid16 = rgStep[grid32];
  grid8  = rgStep[grid16];
  grid4  = rgStep[grid8];
  grid2  = rgStep[grid4];

  (* 3. Symbolic Gaussian Scale-Space Invariance of the 4-Point Center Vortex Square *)
  gaussKernel[px_, py_, sig_] := Exp[-(px^2 + py^2) / (2 * sig^2)] / (2 * Pi * sig^2);
  convVortex = Simplify[
    Integrate[
      u * v * Exp[-(u^2 + v^2) / (2 * w^2)] * gaussKernel[x - u, y - v, sigma],
      {u, -Infinity, Infinity}, {v, -Infinity, Infinity},
      Assumptions -> {sigma > 0, w > 0, Element[{x, y}, Reals]}
    ],
    Assumptions -> {sigma > 0, w > 0}
  ];
  gradVortex = Simplify[Grad[convVortex, {x, y}], Assumptions -> {sigma > 0, w > 0}];
  criticalPts = Simplify[
    Solve[gradVortex == {0, 0} && x != 0 && y != 0, {x, y}, Reals],
    Assumptions -> {sigma > 0, w > 0}
  ];
  effWidth = Sqrt[sigma^2 + w^2];
  fourCenterValues = Simplify[
    Table[convVortex /. {x -> sx * effWidth, y -> sy * effWidth}, {sy, {1, -1}}, {sx, {-1, 1}}],
    Assumptions -> {sigma > 0, w > 0}
  ];
  binary0110 = Map[Boole[Simplify[# > 0, Assumptions -> {sigma > 0, w > 0}]] &, fourCenterValues, {2}];
  binary1001 = Map[Boole[Simplify[# < 0, Assumptions -> {sigma > 0, w > 0}]] &, fourCenterValues, {2}];

  (* 4. Sphere Pinnacle-to-Circumference Blowup vs 5-Layer TPH Routing *)
  pPinnacle = {0.0040955651, 0.0047648971, 0.9999802609}; (* Point 1 of dmp_pointcloud_recovered.wl *)
  rPinnacle = Norm[pPinnacle[[1 ;; 2]]];
  norm3D = Norm[pPinnacle];
  directStretchGain = 1.0 / rPinnacle;
  directLaplacianBlowup = 1.0 / rPinnacle^2;
  perLayerTPHGain5 = (1.0 / rPinnacle)^(1/5);

  unrenormSteps = Table[(rMid4[[s + 1]] / rMid4[[s]])^2, {s, 1, 3}];
  unrenormCumulative = FoldList[Times, 1.0, Reverse[unrenormSteps]];

  (* 5. Coupled 4-Grid RG Operator & Critical Blowup Threshold *)
  rhoLocal = {1 - 0.504, 1 - 0.651, 1 - 0.797, 1 - 0.944};
  cUp = shellRatios * 0.5;
  MrgTrue[g_] := {
    {rhoLocal[[1]], cUp[[1]],      0,             0},
    {g,             rhoLocal[[2]], cUp[[2]],      0},
    {0,             g,             rhoLocal[[3]], cUp[[3]]},
    {0,             0,             g,             rhoLocal[[4]]}
  };
  bridgeGate = 0.3592; (* CoupledEpoch2TPHLanguageModel Leg-2 tanh(bridge_gate) *)
  evalsTrue = Eigenvalues[MrgTrue[bridgeGate]];
  spectralGapRG = 1.0 - Max[Abs[evalsTrue]];
  crossScaleResponse = Inverse[IdentityMatrix[4] - MrgTrue[bridgeGate]] . {0, 0, 0, 1.0};
  charPolyAt1 = Simplify[Det[IdentityMatrix[4] - MrgTrue[gTopDown]]];
  gCrit = gTopDown /. First[NSolve[charPolyAt1 == 0 && gTopDown > 0, gTopDown, Reals]];

  (* 6. Q5 = 28 + 4 Witness Sub-Square & 3-Clone Shadow-Arm Operators *)
  q5Vertices = Tuples[{0, 1}, 5];
  witness4 = Select[q5Vertices, #[[1 ;; 3]] == {1, 1, 1} &];
  witnessSquareAdj = Normal[AdjacencyMatrix[Subgraph[HypercubeGraph[5], {29, 30, 31, 32}]]];

  P3 = N[{{Cos[-Pi/4], Sin[-Pi/4]}, {Cos[0], Sin[0]}, {Cos[Pi/4], Sin[Pi/4]}}];
  activeOp = Chop[Transpose[P3] . P3];
  shadowMinusSync = Chop[activeOp - Transpose[P3] . DiagonalMatrix[{1, 0, 1}] . P3];
  shadowMinusRetarded = Chop[activeOp - Transpose[P3] . DiagonalMatrix[{0, 1, 1}] . P3];

  <|
    "X0_CenterColumnMax" -> xZeroMax,
    "Y0_HorizLobeMax" -> yZeroMax,
    "ShellBoundaries_r" -> rRings,
    "FourShellEnergies" -> shellEnergies,
    "ShellEnergyRatios" -> shellRatios,
    "RawPinnacleCentrifugal_m9" -> rawCentrifugal,
    "RenormalizedShellCoupling" -> renormCoupling,
    "Terminal_2x2_WitnessSquare" -> grid2,
    "GaussianConvolvedVortexExact" -> convVortex,
    "Exact4CenterExtremaCoords" -> criticalPts,
    "Binary2x2_01_10" -> binary0110,
    "Binary2x2_10_01" -> binary1001,
    "DMP_PinnacleSphereNorm" -> norm3D,
    "DMP_PinnacleRadius_r" -> rPinnacle,
    "DirectPinnacleToEquatorStretch" -> directStretchGain,
    "DirectPinnacleLaplacianBlowup" -> directLaplacianBlowup,
    "PerLayer5StepTPHGain" -> perLayerTPHGain5,
    "UnrenormalizedFineToCoarseBlowup" -> unrenormCumulative,
    "Coupled4ScaleEigenvalues" -> evalsTrue,
    "PositiveRGMassGap" -> spectralGapRG,
    "ConvergentFineToCoarseResponse" -> crossScaleResponse,
    "CriticalBlowupThreshold_gCrit" -> gCrit,
    "Q5_Witness4_Bitstrings" -> witness4,
    "Q5_Witness4_SquareAdjacency" -> witnessSquareAdj,
    "Active3CloneGram" -> activeOp,
    "ShadowMinusSyncArmOp" -> shadowMinusSync,
    "ShadowMinusRetardedArmOp" -> shadowMinusRetarded
  |>
];

RunNShellScalingAnalysis[nList_List : {4, 8, 16, 32, 64, 128}] := Module[
  {
    nMax, kVal, gammaVal, besselZeros, shellEnergies, shellRatios,
    asymptoticRatio, bStarSU3, buildRegimeA, buildRegimeB, buildRegimeC, buildRegimeD,
    critNRegimeA, sweep
  },
  nMax = Max[Append[nList, 20]];
  kVal = N[BesselJZero[1, 3] / 1.88, 20];
  gammaVal = 0.32;
  bStarSU3 = N[11 * 3 / (24 * Pi^2)]; (* OpenAI-YM-20261028 WilsonRegularity.running slope for SU(3) *)

  besselZeros = Prepend[Table[N[BesselJZero[1, s] / kVal, 16], {s, 1, nMax + 2}], 0.0];
  shellEnergies = Table[
    NIntegrate[
      r * (BesselJ[1, kVal * r] * Exp[-gammaVal * r])^2,
      {r, besselZeros[[s]], besselZeros[[s + 1]]},
      WorkingPrecision -> 12, AccuracyGoal -> 8, PrecisionGoal -> 8
    ],
    {s, 1, nMax + 1}
  ];
  shellRatios = Ratios[shellEnergies];
  asymptoticRatio = N[Exp[-2 * gammaVal * Pi / kVal]];

  (* Regime A: Stretched linear interpolation [0.496..0.056] across N shells, constant g = 0.3592 *)
  buildRegimeA[n_Integer, g_ : 0.3592] := Module[{diag, up, down},
    diag = Table[0.496 - (0.496 - 0.056) * (s - 1) / Max[1, n - 1], {s, 1, n}];
    up = 0.5 * Take[shellRatios, n - 1];
    down = ConstantArray[g, n - 1];
    Normal[SparseArray[{Band[{1, 1}] -> diag, Band[{1, 2}] -> up, Band[{2, 1}] -> down}, {n, n}]]
  ];

  (* Regime B: Pinned IR reference scale a(0)=1 (shells 1..4) + constant irrelevant UV damping 0.056 *)
  buildRegimeB[n_Integer, g_ : 0.3592] := Module[{diag, up, down},
    diag = Take[Join[{0.496, 0.349, 0.203, 0.056}, ConstantArray[0.056, Max[0, n - 4]]], n];
    up = 0.5 * Take[shellRatios, n - 1];
    down = ConstantArray[g, n - 1];
    Normal[SparseArray[{Band[{1, 1}] -> diag, Band[{1, 2}] -> up, Band[{2, 1}] -> down}, {n, n}]]
  ];

  (* Regime C: Pinned IR reference a(0)=1 + SU(3) 1-loop Asymptotic Freedom running gate + 2^(-(s-4)) irrelevant UV *)
  buildRegimeC[n_Integer, gRef_ : 0.3592, bScale_ : 2.0] := Module[{diag, up, down},
    diag = Table[If[s <= 4, {0.496, 0.349, 0.203, 0.056}[[s]], 0.056 * bScale^(-(s - 4))], {s, 1, n}];
    up = 0.5 * Take[shellRatios, n - 1];
    down = Table[gRef / Sqrt[1.0 + gRef^2 * bStarSU3 * (s - 1) * Log[bScale]], {s, 1, n - 1}];
    Normal[SparseArray[{Band[{1, 1}] -> diag, Band[{1, 2}] -> up, Band[{2, 1}] -> down}, {n, n}]]
  ];

  (* Regime D (Adversarial Marginal UV): unprojected marginal UV drift rho_s = 1 - 2 b_* g_s^2 -> 1 *)
  buildRegimeD[n_Integer, gRef_ : 0.3592, bScale_ : 2.0] := Module[{gs, diag, up, down},
    gs[s_] := gRef / Sqrt[1.0 + gRef^2 * bStarSU3 * (s - 1) * Log[bScale]];
    diag = Table[If[s <= 4, {0.496, 0.349, 0.203, 0.056}[[s]], 1.0 - 2.0 * bStarSU3 * gs[s]^2], {s, 1, n}];
    up = Table[0.5 * shellRatios[[s]] * (gs[s + 1] / gRef)^2, {s, 1, n - 1}];
    down = Table[gs[s]^2, {s, 1, n - 1}];
    Normal[SparseArray[{Band[{1, 1}] -> diag, Band[{1, 2}] -> up, Band[{2, 1}] -> down}, {n, n}]]
  ];

  critNRegimeA = SelectFirst[Range[4, 20], Max[Abs[Eigenvalues[buildRegimeA[#]]]] >= 1.0 &];

  sweep = Table[
    Module[{mA = buildRegimeA[n], mB = buildRegimeB[n], mC = buildRegimeC[n], mD = buildRegimeD[n],
            rA, rB, rC, rD, uvToIrC},
      rA = Max[Abs[Eigenvalues[mA]]];
      rB = Max[Abs[Eigenvalues[mB]]];
      rC = Max[Abs[Eigenvalues[mC]]];
      rD = Max[Abs[Eigenvalues[mD]]];
      uvToIrC = Inverse[IdentityMatrix[n] - mC][[1, n]];
      <|
        "N" -> n,
        "RegimeA_Stretched_Gap" -> 1.0 - rA,
        "RegimeB_PinnedIR_ConstG_Gap" -> 1.0 - rB,
        "RegimeC_PinnedIR_SU3AF_Gap" -> 1.0 - rC,
        "RegimeC_PhysicalMassRate_mEff" -> -Log[rC],
        "RegimeC_UVtoIR_Resolvent_1N" -> uvToIrC,
        "RegimeD_MarginalUV_Gap" -> 1.0 - rD
      |>
    ],
    {n, nList}
  ];

  <|
    "AnalyticBesselShellLimit" -> asymptoticRatio,
    "OpenAI_SU3_RunningSlope_bStar" -> bStarSU3,
    "RegimeA_FirstBlowupShell_Nstar" -> critNRegimeA,
    "ToeplitzCeiling_RegimeA" -> 0.496 + 2 * Sqrt[0.3592 * 0.5 * asymptoticRatio],
    "NShellSweep" -> sweep
  |>
];

End[];
EndPackage[];
