Get[FileNameJoin[{DirectoryName[$InputFileName], "LeanImportGraphLib.wl"}]];

Module[{audit, summary},
  audit = LeanProofMapAuditAssociation[];
  summary = <|
    "ActualSrcFiles" -> Length[audit["ActualFiles"]],
    "DocumentedEntries" -> Length[audit["DocumentedFiles"]],
    "CommonFiles" -> Length[audit["CommonFiles"]],
    "MissingInDoc" -> audit["MissingInDoc"],
    "MissingInSrc" -> audit["MissingInSrc"],
    "MismatchCount" -> Length[audit["Mismatches"]]
  |>;
  Print[ExportString[summary, "JSON", "Compact" -> False]];
]