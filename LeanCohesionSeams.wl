Get[FileNameJoin[{DirectoryName[$InputFileName], "LeanImportGraphLib.wl"}]];

Module[{ranking, top},
  ranking = LeanAggregatorRanking[];
  top = Take[ranking, UpTo[15]];
  Print[ExportString[top, "JSON", "Compact" -> False]];
]