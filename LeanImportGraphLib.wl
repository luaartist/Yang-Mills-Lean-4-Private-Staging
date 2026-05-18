ClearAll[
  LeanProjectRoot,
  LeanSrcDirectory,
  LeanProofMapPath,
  LeanFilePaths,
  LeanFileNames,
  LeanKnownFiles,
  LeanImportAssociation,
  LeanReverseImportAssociation,
  LeanProofMapAssociation,
  LeanProofMapAuditAssociation,
  LeanDependencyClosure,
  LeanDependentsClosure,
  LeanUpstreamGraph,
  LeanPathToTargetAssociation,
  LeanModulesOffTargetPath,
  LeanAggregatorRanking
];

LeanProjectRoot[] := DirectoryName[$InputFileName];

LeanSrcDirectory[root_ : LeanProjectRoot[]] := FileNameJoin[{root, "src"}];

LeanProofMapPath[root_ : LeanProjectRoot[]] := FileNameJoin[{root, "Lean_Proof_Map.txt"}];

LeanFilePaths[root_ : LeanProjectRoot[]] := Sort @ FileNames["*.lean", LeanSrcDirectory[root]];

LeanFileNames[root_ : LeanProjectRoot[]] := FileNameTake /@ LeanFilePaths[root];

LeanKnownFiles[root_ : LeanProjectRoot[]] := AssociationThread[LeanFileNames[root], LeanFilePaths[root]];

leanImportTargets[text_String, knownFiles_List] := Module[
  {lines, importLines, rawTargets, normalizedTargets},
  lines = StringSplit[text, {"\r\n", "\n", "\r"}];
  importLines = Select[StringTrim /@ lines, StringStartsQ[#, "import "] &];
  rawTargets = Flatten[
    StringSplit[StringTrim @ StringDrop[#, StringLength["import "]]] & /@ importLines
  ];
  normalizedTargets = (Last @ StringSplit[#, "."]) <> ".lean" & /@ rawTargets;
  Sort @ DeleteDuplicates @ Select[normalizedTargets, MemberQ[knownFiles, #] &]
];

LeanImportAssociation[root_ : LeanProjectRoot[]] := Module[
  {known = LeanKnownFiles[root], names},
  names = Keys[known];
  AssociationMap[
    leanImportTargets[Import[known[#], "Text"], names] &,
    names
  ]
];

LeanReverseImportAssociation[root_ : LeanProjectRoot[]] := Module[
  {imports, names, edges, grouped},
  imports = LeanImportAssociation[root];
  names = Keys[imports];
  edges = Flatten[KeyValueMap[Thread[#1 -> #2] &, imports], 1];
  grouped = GroupBy[edges, Last -> First, Sort @ DeleteDuplicates @ # &];
  AssociationMap[Lookup[grouped, #, {}] &, names]
];

LeanProofMapAssociation[root_ : LeanProjectRoot[]] := Module[
  {lines, lineCount, index = 1, doc = <||>, headingQ, headingName, imports, cursor, payload},
  lines = StringSplit[Import[LeanProofMapPath[root], "Text"], {"\r\n", "\n", "\r"}];
  lineCount = Length[lines];
  headingQ[s_String] := StringMatchQ[StringTrim[s], RegularExpression["[A-Za-z0-9_]+\\.lean(\\s*\\(.*\\))?"]];
  headingName[s_String] := First @ StringCases[StringTrim[s], RegularExpression["([A-Za-z0-9_]+\\.lean)"] -> "$1"];
  While[index <= lineCount,
    If[headingQ[lines[[index]]],
      imports = {};
      cursor = index + 1;
      While[
        cursor <= lineCount &&
          ! headingQ[lines[[cursor]]] &&
          ! StringStartsQ[StringTrim[lines[[cursor]]], "Level "] &&
          ! StringStartsQ[StringTrim[lines[[cursor]]], "#"],
        If[StringStartsQ[StringTrim[lines[[cursor]]], "Imports:"],
          payload = StringTrim @ StringDrop[StringTrim[lines[[cursor]]], StringLength["Imports:"]];
          imports = If[
            payload === "",
            {},
            StringTrim /@ StringSplit[payload, ","]
          ];
          imports = If[StringEndsQ[#, ".lean"], #, # <> ".lean"] & /@ imports;
          Break[];
        ];
        cursor++;
      ];
      doc[headingName[lines[[index]]]] = Sort @ DeleteDuplicates @ imports;
      index = cursor;,
      index++;
    ];
  ];
  doc
];

LeanProofMapAuditAssociation[root_ : LeanProjectRoot[]] := Module[
  {actual, doc, actualNames, docNames, common, missingDoc, missingSrc, mismatches},
  actual = LeanImportAssociation[root];
  doc = LeanProofMapAssociation[root];
  actualNames = Sort @ Keys[actual];
  docNames = Sort @ Keys[doc];
  common = Intersection[actualNames, docNames];
  missingDoc = Complement[actualNames, docNames];
  missingSrc = Complement[docNames, actualNames];
  mismatches = Association @ Cases[
    common,
    name_ /; Lookup[actual, name, {}] =!= Lookup[doc, name, {}] :>
      (name -> <|
        "Actual" -> Lookup[actual, name, {}],
        "Documented" -> Lookup[doc, name, {}],
        "OnlyInActual" -> Complement[Lookup[actual, name, {}], Lookup[doc, name, {}]],
        "OnlyInDoc" -> Complement[Lookup[doc, name, {}], Lookup[actual, name, {}]]
      |>)
  ];
  <|
    "ActualFiles" -> actualNames,
    "DocumentedFiles" -> docNames,
    "CommonFiles" -> common,
    "MissingInDoc" -> missingDoc,
    "MissingInSrc" -> missingSrc,
    "Mismatches" -> mismatches
  |>
];

LeanDependencyClosure[root_ : LeanProjectRoot[], target_ : "Millennium.lean"] := Module[
  {imports = LeanImportAssociation[root]},
  FixedPoint[
    Sort @ DeleteDuplicates @ Join[#, Flatten @ Lookup[imports, #, {}]] &,
    {target}
  ]
];

LeanDependentsClosure[root_ : LeanProjectRoot[], target_ : "Millennium.lean"] := Module[
  {reverse = LeanReverseImportAssociation[root]},
  FixedPoint[
    Sort @ DeleteDuplicates @ Join[#, Flatten @ Lookup[reverse, #, {}]] &,
    {target}
  ]
];

LeanUpstreamGraph[root_ : LeanProjectRoot[]] := Module[
  {imports, edges},
  imports = LeanImportAssociation[root];
  edges = Flatten[KeyValueMap[Thread[#2 -> #1] &, imports], 1];
  Graph[edges, VertexLabels -> "Name"]
];

LeanPathToTargetAssociation[root_ : LeanProjectRoot[], target_ : "Millennium.lean"] := Module[
  {graph, names},
  graph = LeanUpstreamGraph[root];
  names = LeanFileNames[root];
  AssociationMap[Quiet @ FindShortestPath[graph, #, target] &, names]
];

LeanModulesOffTargetPath[root_ : LeanProjectRoot[], target_ : "Millennium.lean"] := Module[
  {names, closure},
  names = LeanFileNames[root];
  closure = LeanDependencyClosure[root, target];
  Complement[names, closure]
];

LeanAggregatorRanking[root_ : LeanProjectRoot[]] := Module[
  {imports, reverse, audit, driftSize},
  imports = LeanImportAssociation[root];
  reverse = LeanReverseImportAssociation[root];
  audit = LeanProofMapAuditAssociation[root]["Mismatches"];
  driftSize[name_] := If[
    KeyExistsQ[audit, name],
    Length[audit[name, "OnlyInActual"]] + Length[audit[name, "OnlyInDoc"]],
    0
  ];
  SortBy[
    Table[
      <|
        "File" -> name,
        "Imports" -> Length[Lookup[imports, name, {}]],
        "Dependents" -> Length[Lookup[reverse, name, {}]],
        "DocDrift" -> driftSize[name],
        "Score" -> Length[Lookup[imports, name, {}]] + Length[Lookup[reverse, name, {}]] + driftSize[name]
      |>,
      {name, Keys[imports]}
    ],
    - #Score &
  ]
];