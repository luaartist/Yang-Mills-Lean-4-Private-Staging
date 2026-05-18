Get[FileNameJoin[{DirectoryName[$InputFileName], "LeanImportGraphLib.wl"}]];

Module[
  {target = "Millennium.lean", core = "MillenniumCore.lean", dependencyClosure, offPath, coreClosure, paths, report},
  dependencyClosure = LeanDependencyClosure[DirectoryName[$InputFileName], target];
  offPath = LeanModulesOffTargetPath[DirectoryName[$InputFileName], target];
  coreClosure = LeanDependencyClosure[DirectoryName[$InputFileName], core];
  paths = Select[LeanPathToTargetAssociation[DirectoryName[$InputFileName], target], # =!= {} &];
  report = <|
    "Target" -> target,
    "DependencyClosureSize" -> Length[dependencyClosure],
    "DependencyClosure" -> dependencyClosure,
    "MillenniumCoreClosureSize" -> Length[coreClosure],
    "MillenniumCoreClosure" -> coreClosure,
    "AllModulesReachMillennium" -> (offPath === {}),
    "ModulesOffMillenniumPath" -> offPath,
    "PathCountToMillennium" -> Length[paths]
  |>;
  Print[ExportString[report, "JSON", "Compact" -> False]];
]