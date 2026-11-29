import ProSto.Poisson.InsurancePoissonRuinLadderConcatenation

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

def insuranceRuinLadderOvershoot (c : ℝ) (u : ℕ → ℝ) : ℝ :=
  insuranceRuinLadderSum (fun i (v : ℕ → ℝ) => v i)
    ((insuranceRuinLadderFirstCrossing (fun i (v : ℕ → ℝ) => v i) c u).untopD 0) u

theorem insuranceRuinLadderOvershoot_measurable (c : ℝ) :
    Measurable (insuranceRuinLadderOvershoot c) := by
  have hm (n : ℕ) : Measurable (fun u : ℕ → ℝ =>
      insuranceRuinLadderSum (fun i v => v i) n u) := by
    unfold insuranceRuinLadderSum
    fun_prop
  have hf : Measurable (fun q : (ℕ → ℝ) × ℕ =>
      insuranceRuinLadderSum (fun i v => v i) q.2 q.1) :=
    measurable_from_prod_countable_left hm
  have ht : Measurable (fun u : ℕ → ℝ =>
      (insuranceRuinLadderFirstCrossing (fun i v => v i) c u).untopD 0) :=
    (measurable_of_countable (fun t : WithTop ℕ => t.untopD 0)).comp
      (insuranceRuinLadder_crossing_functional_measurable c)
  exact hf.comp (measurable_id.prodMk ht)

theorem insuranceRuinLadderOvershoot_gt {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (c : ℝ) (ω : Ω) (hf : insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤) :
    c < insuranceRuinLadderOvershoot c (fun i => Z i ω) := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp hf
  have hh := insuranceRuinLadderFirstCrossing_positive_overshoot Z c ω hf
  have he : insuranceRuinLadderFirstCrossing (fun i (u : ℕ → ℝ) => u i) c (fun i => Z i ω) =
      insuranceRuinLadderFirstCrossing Z c ω := rfl
  rw [← hn] at hh
  change c < insuranceRuinLadderSum Z n ω at hh
  unfold insuranceRuinLadderOvershoot
  rw [he,← hn]
  change c < insuranceRuinLadderSum Z n ω
  exact hh

end ProSto.Poisson
