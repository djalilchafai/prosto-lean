import ProSto.Martingales.SourceSubmartingaleL1Bounded
import ProSto.Martingales.SourcePolyaUrnExample
import ProSto.Martingales.SourceWrightFisherExample

/-!
# Remarks after `doobsousmartborL1`

Source: `ch-martingales.tex`, lines 1899–1934: remark on supermartingales with
bounded negative parts (and the counterexample to the naive constant shift),
remark on positive martingales (Pólya, Wright–Fisher), and remark on the
equivalence of the two convergence theorems.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ProSto.Martingales

/-- Lines 1901–1906: if `Y` is a supermartingale with `sup E(Yₙ⁻) < ∞`, then
`-Y` is a submartingale with `sup E((-Yₙ)⁺) < ∞`, and by `doobsousmartborL1`
`Yₙ` converges a.s. to an integrable variable. -/
theorem source_supermartingale_bounded_negative_part_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ)
    (hY : Supermartingale Y ℱ μ)
    (hNeg : BddAbove (Set.range fun n : ℕ => ∫ ω, max (-Y n ω) 0 ∂μ)) :
    Submartingale (-Y) ℱ μ ∧
      BddAbove (Set.range fun n : ℕ => ∫ ω, max ((-Y) n ω) 0 ∂μ) ∧
      ∃ Yinf : Ω → ℝ, Integrable Yinf μ ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Yinf ω)) := by
  have hS : Submartingale (-Y) ℱ μ := hY.neg
  have hB : BddAbove (Set.range fun n : ℕ => ∫ ω, max ((-Y) n ω) 0 ∂μ) := by
    simpa using hNeg
  refine ⟨hS, hB, ?_⟩
  obtain ⟨h1, h3⟩ := source_submartingale_L1_bounded_theorem ℱ (-Y) hS
  obtain ⟨L, hL, hconv, _⟩ := h1 (h3.mpr hB)
  refine ⟨-L, hL.neg, ?_⟩
  filter_upwards [hconv] with ω hω
  simpa using hω.neg

/-! ### Line 1907–1908: the naive shift by `sup E(Y⁻)` fails. -/

/-- Fair coin on `Bool`. -/
noncomputable def remarkCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure remarkCoin := by
  constructor
  simp [remarkCoin]
  rw [← two_mul]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The trivial (full) filtration on `Bool`. -/
def remarkFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

/-- The constant process `Yₙ = ±1`. -/
def remarkY : ℕ → Bool → ℝ := fun _ b => if b then 1 else -1

/-- Lines 1907–1908: `Y` (constant `±1` with probability `1/2`) is a
supermartingale (indeed a martingale) with `sup E(Yₙ⁻) = 1/2 < ∞`, yet
neither `Yₙ - 1/2` nor `Yₙ + 1/2` is a.s. nonnegative: subtracting (or adding)
the constant `sup E(Yₙ⁻)` does not produce a positive supermartingale. -/
theorem source_supermartingale_constant_shift_counterexample :
    Supermartingale remarkY remarkFiltration remarkCoin ∧
      BddAbove (Set.range fun n : ℕ => ∫ ω, max (-remarkY n ω) 0 ∂remarkCoin) ∧
      sSup (Set.range fun n : ℕ => ∫ ω, max (-remarkY n ω) 0 ∂remarkCoin) = 1 / 2 ∧
      ¬ (∀ n, 0 ≤ᵐ[remarkCoin] fun ω => remarkY n ω -
          sSup (Set.range fun n : ℕ => ∫ ω, max (-remarkY n ω) 0 ∂remarkCoin)) ∧
      ¬ (∀ n, 0 ≤ᵐ[remarkCoin] fun ω => remarkY n ω +
          sSup (Set.range fun n : ℕ => ∫ ω, max (-remarkY n ω) 0 ∂remarkCoin)) := by
  have hInt (n : ℕ) : ∫ ω, max (-remarkY n ω) 0 ∂remarkCoin = 1 / 2 := by
    have hsplit : remarkCoin = (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by
      simp [remarkCoin, smul_add]
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [hsplit, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [remarkY]
  have hRange : (Set.range fun n : ℕ => ∫ ω, max (-remarkY n ω) 0 ∂remarkCoin) = {1 / 2} := by
    ext x; simp [hInt]
  have hfalse : remarkCoin {false} ≠ 0 := by
    simp [remarkCoin]
  have hnot (c : ℝ) (hc : c < 1) : ¬ (0 ≤ᵐ[remarkCoin] fun ω => remarkY 0 ω + c) := by
    intro h
    rw [Filter.EventuallyLE, ae_iff] at h
    apply hfalse
    refine measure_mono_null (fun ω hω => ?_) h
    simp only [Set.mem_singleton_iff] at hω
    subst hω
    simp [remarkY]
    linarith
  refine ⟨?_, ⟨1 / 2, by rw [hRange]; simp⟩, by rw [hRange]; simp, ?_, ?_⟩
  · have hm : Martingale remarkY remarkFiltration remarkCoin := by
      have h := martingale_const_fun remarkFiltration remarkCoin
        (f := fun b : Bool => if b then (1 : ℝ) else -1)
        (by
          change StronglyMeasurable (fun b : Bool => if b then (1 : ℝ) else -1)
          exact (measurable_of_finite _).stronglyMeasurable) (Integrable.of_finite)
      exact h
    exact hm.supermartingale
  · intro h
    rw [hRange, csSup_singleton] at h
    exact hnot (-(1 / 2)) (by norm_num) (by simpa [sub_eq_add_neg] using h 0)
  · intro h
    rw [hRange, csSup_singleton] at h
    exact hnot (1 / 2) (by norm_num) (h 0)

/-- Lines 1914–1916: a positive martingale is bounded in `L¹`
(`E|Mₙ| = E(Mₙ) = E(M₀)`); as a submartingale bounded in `L¹`
(`doobsousmartborL1`) or as a positive supermartingale (`doobsurmartpos`),
it converges a.s. to an integrable variable. -/
theorem source_positive_martingale_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hpos : ∀ n, 0 ≤ᵐ[μ] M n) :
    (∀ n, ∫ ω, |M n ω| ∂μ = ∫ ω, M 0 ω ∂μ) ∧
      BddAbove (Set.range fun n : ℕ => ∫ ω, |M n ω| ∂μ) ∧
      (∃ L : Ω → ℝ, Integrable L μ ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      (∃ L : Ω → ℝ, 0 ≤ᵐ[μ] L ∧ Integrable L μ ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) := by
  have hAbs (n : ℕ) : ∫ ω, |M n ω| ∂μ = ∫ ω, M 0 ω ∂μ := by
    rw [integral_congr_ae ((hpos n).mono fun ω h => abs_of_nonneg h)]
    calc ∫ ω, M n ω ∂μ = ∫ ω, μ[M n | ℱ 0] ω ∂μ := (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, M 0 ω ∂μ := integral_congr_ae (hM.condExp_ae_eq (Nat.zero_le n))
  have hB : BddAbove (Set.range fun n : ℕ => ∫ ω, |M n ω| ∂μ) :=
    ⟨∫ ω, M 0 ω ∂μ, by rintro _ ⟨n, rfl⟩; exact (hAbs n).le⟩
  obtain ⟨h1, _⟩ := source_submartingale_L1_bounded_theorem ℱ M hM.submartingale
  obtain ⟨L, hL, hc, _⟩ := h1 hB
  obtain ⟨L', hL'0, hL', hc', _⟩ :=
    source_positive_supermartingale_theorem ℱ M hM.supermartingale hpos
  exact ⟨hAbs, hB, ⟨L, hL, hc⟩, ⟨L', hL'0, memLp_one_iff_integrable.mp hL', hc'⟩⟩

/-- Lines 1916–1918: the Pólya urn proportion martingale (original model)
converges a.s. to an integrable variable. -/
theorem source_polya_urn_proportion_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → unitInterval)
    (hm : ∀ n, Measurable (U n)) (hi : iIndepFun U P) (hu : ∀ n, HasLaw (U n) volume P) :
    ∃ S : ProSto.Markov.SourceMarkovProcess Ω (ℕ × ℕ), S.measure = P ∧
      (∀ ω, S.trajectory ω 0 = (1, 1)) ∧
      ∃ L : Ω → ℝ, Integrable L P ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => ((S.trajectory ω n).1 : ℝ) / ((n : ℝ) + 2)) atTop
          (𝓝 (L ω)) := by
  obtain ⟨S, hP, h0, hbd, _, hmart⟩ := source_polya_urn_proportion P U hm hi hu
  refine ⟨S, hP, h0, ?_⟩
  obtain ⟨_, _, ⟨L, hL, hc⟩, _⟩ := source_positive_martingale_converges _ _ hmart
    (fun n => Eventually.of_forall fun ω => (hbd n ω).2.2.1)
  exact ⟨L, hL, hc⟩

/-- Lines 1916–1918: the Wright–Fisher count martingale (original model)
converges a.s. to an integrable variable. -/
theorem source_wright_fisher_converges {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) [NeZero N]
    (V : (j : ℕ) → Ω → ProSto.Markov.WrightFisherDriver N j)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1))
      (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) P) :
    ∃ S : ProSto.Markov.SourceMarkovProcess Ω (Fin (N+1)), S.measure = P ∧
      (∀ ω, S.trajectory ω 0 = V 0 ω) ∧
      ∃ L : Ω → ℝ, Integrable L P ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => ((S.trajectory ω n).val : ℝ)) atTop (𝓝 (L ω)) := by
  obtain ⟨S, hP, h0, _, _, hmart⟩ := source_wright_fisher_martingale P N V hm hi hu
  refine ⟨S, hP, h0, ?_⟩
  obtain ⟨_, _, ⟨L, hL, hc⟩, _⟩ := source_positive_martingale_converges _ _ hmart
    (fun n => Eventually.of_forall fun ω => Nat.cast_nonneg _)
  exact ⟨L, hL, hc⟩

/-- Lines 1926–1932: `doobsurmartpos` (convergence part) follows from
`doobsousmartborL1`: if `X` is a positive supermartingale then `-X` is a
submartingale with `sup E((-Xₙ)⁺) = 0 < ∞`, hence bounded in `L¹`, and
`doobsousmartborL1` gives a.s. convergence to an integrable limit. -/
theorem source_positive_supermartingale_via_submartingale_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ) (hpos : ∀ n, 0 ≤ᵐ[μ] X n) :
    Submartingale (-X) ℱ μ ∧
      (∀ n, ∫ ω, max ((-X) n ω) 0 ∂μ = 0) ∧
      sSup (Set.range fun n : ℕ => ∫ ω, max ((-X) n ω) 0 ∂μ) = 0 ∧
      BddAbove (Set.range fun n : ℕ => ∫ ω, |(-X) n ω| ∂μ) ∧
      ∃ Xinf : Ω → ℝ, Integrable Xinf μ ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω)) := by
  have hS : Submartingale (-X) ℱ μ := hX.neg
  have h0 (n : ℕ) : ∫ ω, max ((-X) n ω) 0 ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hpos n] with ω h
    simp only [Pi.neg_apply, Pi.zero_apply] at h ⊢
    exact max_eq_right (by linarith)
  have hR : (Set.range fun n : ℕ => ∫ ω, max ((-X) n ω) 0 ∂μ) = {0} := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; exact h0 n
    · intro hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, h0 0⟩
  have hBpos : BddAbove (Set.range fun n : ℕ => ∫ ω, max ((-X) n ω) 0 ∂μ) := by
    rw [hR]; exact bddAbove_singleton
  obtain ⟨h1, h3⟩ := source_submartingale_L1_bounded_theorem ℱ (-X) hS
  have hB := h3.mpr hBpos
  obtain ⟨L, hL, hc, _⟩ := h1 hB
  refine ⟨hS, h0, by rw [hR]; exact csSup_singleton 0, hB, -L, hL.neg, ?_⟩
  filter_upwards [hc] with ω hω
  simpa using hω.neg

end ProSto.Martingales
