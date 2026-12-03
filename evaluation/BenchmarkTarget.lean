import Lean

/-- Grader-owned marker for the frozen declarations with proof holes. -/
initialize leanNTBenchTarget : Lean.TagAttribute ←
  Lean.registerTagAttribute `leanNTBenchTarget "benchmark target"
