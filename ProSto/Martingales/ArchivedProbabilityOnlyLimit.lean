import ProSto.Martingales.ArchivedTwoStepExcursionNoise
import ProSto.Martingales.ArchivedTwoStepExcursionTransform
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A martingale with a finite probability limit but with no pathwise limit
almost surely, as requested in the archived suggestion at `ch-martingales.tex` line 2001. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace ProSto.Martingales

theorem archived_martingale_probability_without_ae_limit :
    ∃ (P : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure P) (F : Filtration ℕ inferInstance)
      (M : ℕ → (ℕ → Fin 2) → ℝ) (Z : (ℕ → Fin 2) → ℝ),
      Martingale M F P ∧ (∀ n, Integrable (M n) P) ∧ Measurable Z ∧
      TendstoInMeasure P M atTop Z ∧
      (∀ᵐ ω ∂P, ∀ᶠ k in atTop, M (2*k) ω = Z ω) ∧
      (∀ᵐ ω ∂P, ¬ ∃ z : ℝ, Tendsto (fun n => M n ω) atTop (𝓝 z)) := by
  obtain ⟨P,hP,D,A,hm,hi,hI,hmean,hb,_,hprob,hD,hfreq,hodd⟩ := archived_excursion_noise_exists
  let : IsProbabilityMeasure P := hP
  obtain ⟨F,M,hM,hfirst,hpair⟩ := archived_two_step_excursion_transform P D hm hi hI hmean hb
  let Z := fun ω => limUnder atTop (fun k => M (2*k) ω)
  have hMm n : StronglyMeasurable (M n) := (hM.stronglyAdapted n).mono (F.le n)
  have hZ : StronglyMeasurable Z := StronglyMeasurable.limUnder (fun k => hMm (2*k))
  have hev : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, M (2*k) ω = Z ω := by
    filter_upwards [hodd] with ω ho
    obtain ⟨N,hN⟩ := eventually_atTop.mp ho
    have hflat (k : ℕ) (hk : N ≤ k) : M (2*k) ω = M (2*N) ω := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hkn ih => simp [hpair,hN k hkn,ih]
    have he : ∀ᶠ k in atTop, M (2*k) ω = M (2*N) ω := eventually_atTop.mpr ⟨N,hflat⟩
    have ht : Tendsto (fun k => M (2*k) ω) atTop (𝓝 (M (2*N) ω)) :=
      tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
    simpa only [Z,ht.limUnder_eq] using he
  have hdiv : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨2*N,fun n hn => by omega⟩
  let r := fun k : ℕ => 1/(k:ℝ)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  let a := fun n : ℕ => if n%2=0 then 0 else r (n/2)
  have ha : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by dsimp [a,r]; split_ifs <;> positivity)
      (fun n => show a n ≤ r (n/2) by dsimp [a,r]; split_ifs <;> first | positivity | rfl) (hr.comp hdiv)
  let B := fun n ω => M (2*(n/2)) ω - a n
  have hB : TendstoInMeasure P B atTop Z := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => ((hMm _).sub stronglyMeasurable_const).aestronglyMeasurable)
    filter_upwards [hev] with ω hw
    have ht : Tendsto (fun k => M (2*k) ω) atTop (𝓝 (Z ω)) :=
      tendsto_const_nhds.congr' (hw.mono fun _ hh => hh.symm)
    change Tendsto (fun n => M (2*(n/2)) ω - a n) atTop (𝓝 (Z ω))
    simpa only [Function.comp_def,sub_zero] using (ht.comp hdiv).sub ha
  have hoff (n : ℕ) (ω) (hw : ω ∉ A (n/2)) : M n ω = B n ω := by
    by_cases he : n%2=0
    · simp only [B,a,ite_eq_left he,sub_zero,show 2*(n/2)=n by omega]
    · have h := hfirst (n/2) ω
      rw [show 2*(n/2)+1=n by omega,hD,indicator_of_notMem hw] at h
      simpa only [B,a,ite_eq_right he,r,zero_sub,sub_eq_add_neg,zero_add] using h
  have htotal : TendstoInMeasure P M atTop Z := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    intro ε hε
    have hB' := (tendstoInMeasure_iff_measureReal_dist.mp hB) ε hε
    have heq n : P.real (A (n/2)) = r (n/2) := hprob _
    have hsmall : Tendsto (fun n => P.real (A (n/2))) atTop (𝓝 0) := by
      simpa only [heq,Function.comp_def] using hr.comp hdiv
    apply squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => (measureReal_mono (μ := P) (show {ω | ε ≤ dist (M n ω) (Z ω)} ⊆
        {ω | ε ≤ dist (B n ω) (Z ω)} ∪ A (n/2) from fun ω hh => by
          by_cases hw : ω ∈ A (n/2)
          · exact Or.inr hw
          · exact Or.inl (by simpa only [mem_ofPred_eq,hoff n ω hw] using hh))).trans
          (measureReal_union_le _ _)) (by simpa using hB'.add hsmall)
  refine ⟨P,hP,F,M,Z,hM,hM.integrable,hZ.measurable,htotal,hev,?_⟩
  filter_upwards [hfreq] with ω hw
  rintro ⟨z,hz⟩
  have htwo : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨N,fun k hk => by omega⟩
  have hsucc : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨N,fun k hk => by omega⟩
  have hd : Tendsto (fun k => D (2*k) ω) atTop (𝓝 0) := by
    have h := (hz.comp hsucc).sub (hz.comp htwo)
    simpa only [Function.comp_def,hfirst,add_sub_cancel_left,sub_self] using h
  obtain ⟨k,hk,hdk,hrk⟩ := (hw.and_eventually
    ((hd.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).and
      (hr.eventually_lt_const (by norm_num : (0:ℝ)<1/2)))).exists
  rw [hD,indicator_of_mem hk] at hdk
  change 1/(k:ℝ) < 1/2 at hrk
  linarith

end ProSto.Martingales
