import ProSto.Basics.SourceConvergenceConverses
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Finite linear combinations and continuous mappings in ch-rappels.tex
lines 394–397. The probability and mean-order modes use the source definitions. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem source_prob_iff {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} :
    SourceProbabilityConverges P X Y ↔ TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  rfl

private theorem scalar_map {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (m : ∀ n, Measurable (X n))
    (f : ℝ → ℝ) (hf : Continuous f) (h : TendstoInMeasure P X atTop Y) :
    TendstoInMeasure P (fun n => f ∘ X n) atTop (f ∘ Y) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf.measurable.comp (m n)).aestronglyMeasurable)).mpr
  intro ns hn
  obtain ⟨ks,hk,hks⟩ := (h.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ks,hk,hks.mono fun ω hω => hf.continuousAt.tendsto.comp hω⟩

private theorem prob_add {X Z : ℕ → Ω → ℝ} {Y W : Ω → ℝ}
    (m : ∀ n, Measurable (X n)) (m' : ∀ n, Measurable (Z n))
    (h : TendstoInMeasure P X atTop Y) (h' : TendstoInMeasure P Z atTop W) :
    TendstoInMeasure P (fun n => X n + Z n) atTop (Y+W) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ((m n).add (m' n)).aestronglyMeasurable)).mpr
  intro ns hn
  obtain ⟨as,ha,ha'⟩ := (h.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨bs,hb,hb'⟩ := (h'.comp (hn.comp ha).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨as ∘ bs,ha.comp hb,?_⟩
  filter_upwards [ha',hb'] with ω hω gω
  exact (hω.comp hb.tendsto_atTop).add gω

/-- Finite linear combinations on the same original space preserve all
three source modes. The difference-norm conclusion is valid without an extra
boundedness assumption on the observations. -/
theorem source_convergence_finite_linear {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (X : ι → ℕ → Ω → ℝ) (Y : ι → Ω → ℝ) (hm : ∀ i n, Measurable (X i n))
    (hy : ∀ i, Measurable (Y i)) (p : ℝ) (hp : 1≤p) :
    let Z := fun n ω => ∑ i ∈ s, c i * X i n ω
    let V := fun ω => ∑ i ∈ s, c i * Y i ω
    ((∀ i∈s, ∀ᵐ ω ∂P, Tendsto (fun n => X i n ω) atTop (𝓝 (Y i ω))) →
      ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (V ω))) ∧
    ((∀ i∈s, SourceProbabilityConverges P (X i) (Y i)) → SourceProbabilityConverges P Z V) ∧
    ((∀ i∈s, SourceMeanOrderConverges P (X i) (Y i) p) → SourceMeanOrderConverges P Z V p) := by
  classical
  intro Z V
  refine ⟨?_,?_,?_⟩
  · intro h
    have ev := (ae_all_iff (ι:=s)).mpr fun i => h i.val i.prop
    filter_upwards [ev] with ω hω
    exact tendsto_finsetSum s (fun i hi => tendsto_const_nhds.mul (hω ⟨i,hi⟩))
  · intro h
    apply source_prob_iff.mpr
    change TendstoInMeasure P (fun n ω => ∑ i ∈ s,c i * X i n ω) atTop (fun ω => ∑ i ∈ s,c i * Y i ω)
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      intro ε hε
      simp [not_le.mpr hε]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      apply prob_add (fun n => measurable_const.mul (hm i n)) (fun n => by fun_prop)
      · exact scalar_map (hm i) (fun x => c i*x) (by fun_prop) (source_prob_iff.mp (h _ (by simp)))
      · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
  · intro h
    let q := ENNReal.ofReal p
    have hq : 1≤q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
    have hp0 : 0<p := by linarith
    have qR : q.toReal=p := ENNReal.toReal_ofReal hp0.le
    have norm_eq (f g : Ω → ℝ) (hmf : Measurable f) (hmg : Measurable g) :
        eLpNorm (f-g) q P = (∫⁻ ω, (‖f ω-g ω‖₊:ℝ≥0∞)^p ∂P)^(1/p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa [q] using hp0) ENNReal.ofReal_ne_top (hmf.sub hmg).aestronglyMeasurable,qR]
      rfl
    have conv (i : ι) (hi : i∈s) : Tendsto (fun n => eLpNorm (X i n-Y i) q P) atTop (𝓝 0) := by
      simpa only [SourceMeanOrderConverges,norm_eq _ _ (hm i _) (hy i)] using h i hi
    have mag (i : ι) (hi : i∈s) : Tendsto (fun n => ‖c i‖ₑ * eLpNorm (X i n-Y i) q P) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a:=‖c i‖ₑ) (conv i hi) (Or.inr (by simp))
    have tend : Tendsto (fun n => eLpNorm (Z n - V) q P) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_finsetSum s mag) (fun _ => zero_le) _
      intro n
      have he : Z n - V = ∑ i ∈ s, c i • (X i n - Y i) := by
        ext ω
        simp [Z,V,Finset.sum_sub_distrib,mul_sub]
      change eLpNorm (Z n - V) q P ≤ _
      rw [he]
      simpa only [eLpNorm_const_smul] using (eLpNorm_sum_le (μ:=P) (s:=s) (f:=fun i => c i • (X i n-Y i)) hq)
    have mZ (n : ℕ) : Measurable (Z n) := by dsimp [Z]; fun_prop
    have mV : Measurable V := by dsimp [V]; fun_prop
    simpa only [SourceMeanOrderConverges,norm_eq _ _ (mZ _) mV] using tend

/-- Continuous maps preserve almost sure, probability, and weak convergence
of the original observations. The weak statement uses the actual image laws. -/
theorem source_continuous_mapping_stability (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (f : ℝ → ℝ) (hf : Continuous f) :
    ((∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) →
      ∀ᵐ ω ∂P, Tendsto (fun n => f (X n ω)) atTop (𝓝 (f (Y ω)))) ∧
    (SourceProbabilityConverges P X Y →
      SourceProbabilityConverges P (fun n => f ∘ X n) (f ∘ Y)) ∧
    (TendstoInDistribution X atTop Y (fun _ => P) P →
      TendstoInDistribution (fun n => f ∘ X n) atTop (f ∘ Y) (fun _ => P) P) := by
  exact ⟨fun h => h.mono fun ω hω => hf.continuousAt.tendsto.comp hω,
    fun h => source_prob_iff.mpr (scalar_map hm f hf (source_prob_iff.mp h)),
    fun h => h.continuous_comp hf⟩

end ProSto.Basics
