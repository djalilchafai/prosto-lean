import ProSto.Basics.CVduiUIProbabilityCore

/-!
# Compatibility import for the generic UI/probability split

The source-level generic epsilon–delta argument is defined in
`CVduiUIProbabilityCore`, whose dependency graph contains only the eventwise
uniform-integrability criterion. This module keeps the earlier import path
available without importing the separate, still unaudited NNReal difference
formalization.
-/
