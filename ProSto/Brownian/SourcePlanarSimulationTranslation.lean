import Mathlib.Data.List.OfFn
import Mathlib.Basic.Real.Basic

/-! The plotted line data of the two snippets in translation difference D01.
For a real matrix, MATLAB/Octave's default cumulative sum acts on its first
nonsingleton dimension. A one-argument matrix plot draws each column against
its one-based row indices. A two-argument vector plot pairs coordinates.
The Octave probe and MATLAB documentation supporting this interpretation are
recorded in the independent D01 semantic audit. -/

namespace ProSto.Brownian.PlanarSimulation

/-- Store a two-row matrix in its original column order. -/
def incrementColumns {n : ℕ} (G : Fin 2 → Fin n → ℝ) : List (ℝ × ℝ) :=
  List.ofFn fun j => (G 0 j, G 1 j)

/-- English line 66. First accumulate down the two rows of each column, then
plot the resulting column against horizontal coordinates 1 and 2. -/
def englishCaptionPlot {n : ℕ} (G : Fin 2 → Fin n → ℝ) : List (List (ℝ × ℝ)) :=
  let values := (incrementColumns G).map fun p => (p.1, p.1 + p.2)
  values.map fun p => [(1, p.1), (2, p.2)]

/-- French line 68. Accumulate each row across time and prepend zero. Each
scan includes this initial zero. Plot the resulting coordinate rows together. -/
def frenchCaptionPlot {n : ℕ} (G : Fin 2 → Fin n → ℝ) : List (List (ℝ × ℝ)) :=
  let increments := incrementColumns G
  let xs := (increments.map Prod.fst).scanl (· + ·) 0
  let ys := (increments.map Prod.snd).scanl (· + ·) 0
  [xs.zip ys]

/-- The English command draws the stated pair of vertices for each input
column. The second row supplies a vertical displacement in its own series. -/
theorem englishCaptionPlot_lines {n : ℕ} (G : Fin 2 → Fin n → ℝ) :
    englishCaptionPlot G =
      List.ofFn (fun j : Fin n => [((1 : ℝ), G 0 j), (2, G 0 j + G 1 j)]) := by
  simp [englishCaptionPlot, incrementColumns, List.map_ofFn, Function.comp_def]

private theorem zip_coordinate_scans (steps : List (ℝ × ℝ)) (p : ℝ × ℝ) :
    ((steps.map Prod.fst).scanl (· + ·) p.1).zip
      ((steps.map Prod.snd).scanl (· + ·) p.2) = steps.scanl (· + ·) p := by
  induction steps generalizing p with
  | nil => rfl
  | cons v tail ih =>
    simp only [List.map_cons, List.scanl_cons, List.zip_cons_cons, Prod.mk.eta]
    exact congrArg (p :: ·) (ih (p + v))

/-- The French command draws one line whose vertices are the successive
planar partial sums of the matrix columns, starting at the origin. -/
theorem frenchCaptionPlot_partial_sums {n : ℕ} (G : Fin 2 → Fin n → ℝ) :
    frenchCaptionPlot G = [(incrementColumns G).scanl (· + ·) (0 : ℝ × ℝ)] := by
  exact congrArg (fun l => [l]) (zip_coordinate_scans (incrementColumns G) 0)

/-- For every input of the captions' printed shape the English output is
1,000 lines of two points each. The French output has a single 1,001-vertex
line from the origin. Thus the two operations give different plot data. -/
theorem printed_planar_simulation_outputs_differ (G : Fin 2 → Fin 1000 → ℝ) :
    (englishCaptionPlot G).length = 1000 ∧
    (∀ line ∈ englishCaptionPlot G, line.length = 2) ∧
    (∃ line, frenchCaptionPlot G = [line] ∧ line.length = 1001 ∧
      line.head? = some (0 : ℝ × ℝ)) ∧
    englishCaptionPlot G ≠ frenchCaptionPlot G := by
  have he : (englishCaptionPlot G).length = 1000 := by rw [englishCaptionPlot_lines, List.length_ofFn]
  refine ⟨he, ?_, ?_, ?_⟩
  · intro line hl
    rw [englishCaptionPlot_lines, List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    rfl
  · refine ⟨_, frenchCaptionPlot_partial_sums G, ?_, ?_⟩
    · rw [List.length_scanl, incrementColumns, List.length_ofFn]
    · exact List.head?_scanl
  · intro h
    have hf : (frenchCaptionPlot G).length = 1 := by simp [frenchCaptionPlot_partial_sums]
    exact (by decide : (1000 : ℕ) ≠ 1) (he.symm.trans ((congrArg List.length h).trans hf))

end ProSto.Brownian.PlanarSimulation
