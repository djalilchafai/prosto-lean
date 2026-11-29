import ProSto.Basics.SourceLawConvergenceTestClasses
import Mathlib.Probability.CDF
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology NNReal

/-! # Wasserstein convergence = convergence in law + moments, `ch-rappels.tex` lines 218–222

"La topologie de la convergence en loi renforcée par la convergence des moments absolus
jusqu'à l'ordre `p` correspond exactement à la convergence pour la distance de couplage de
Kantorovich–Monge–Wasserstein."

For probability measures on `ℝ` and `p ≥ 1` we define couplings (measures on `ℝ × ℝ` with
prescribed marginals) and the coupling distance
`W_p(μ,ν) = inf_π (∫ |x-y|^p dπ)^(1/p)` (valued in `[0,∞]`, no junk), and prove, for a limit law
with finite absolute moment of order `p`:

`W_p(μₙ, μ) → 0  ⟺  μₙ → μ in law and ∫|x|^q dμₙ → ∫|x|^q dμ for all 0 ≤ q ≤ p
                  ⟺  μₙ → μ in law and ∫|x|^p dμₙ → ∫|x|^p dμ`,

plus the random-variable form with Mathlib's `TendstoInDistribution`.

Proof: a near-optimal coupling gives convergence of bounded Lipschitz tests (hence weak
convergence by the Portmanteau Lipschitz criterion) and of the `Lᵖ` norms (Minkowski).
Conversely the quantile coupling `(F_n⁻¹(U), F⁻¹(U))`, `U` uniform on `(0,1)`, is used:
quantiles converge almost everywhere (distribution functions converge at continuity points,
by the accepted `source_law_convergence_iff_cdf`), and a generalized dominated convergence
theorem (Pratt's lemma, proved here from Fatou) turns convergence of the `p`-th moments into
`Lᵖ` convergence of the quantiles and into convergence of all moments of order `q ≤ p`.
-/

noncomputable section
namespace ProSto.Basics.WassersteinSource

/-- Generalized dominated convergence (Pratt), for `ℝ≥0∞`-valued functions. -/
theorem lintegral_tendsto_of_le_of_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : ℕ → α → ℝ≥0∞} {F G : α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n)) (hF : Measurable F)
    (hG : Measurable G) (hfg : ∀ n x, f n x ≤ g n x)
    (hfF : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hgG : ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    (hint : Tendsto (fun n => ∫⁻ x, g n x ∂ν) atTop (𝓝 (∫⁻ x, G x ∂ν)))
    (hGfin : ∫⁻ x, G x ∂ν ≠ ∞) :
    Tendsto (fun n => ∫⁻ x, f n x ∂ν) atTop (𝓝 (∫⁻ x, F x ∂ν)) := by
  have hFG : ∀ᵐ x ∂ν, F x ≤ G x := by
    filter_upwards [hfF, hgG] with x h1 h2
    exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hfg n x)
  have hGlt : ∀ᵐ x ∂ν, G x < ∞ := ae_lt_top hG hGfin
  -- Fatou for `f n`
  have hlow : ∫⁻ x, F x ∂ν ≤ liminf (fun n => ∫⁻ x, f n x ∂ν) atTop := by
    calc ∫⁻ x, F x ∂ν = ∫⁻ x, liminf (fun n => f n x) atTop ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfF] with x hx
          exact hx.liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le hf
  -- Fatou for `g n - f n`
  set h : ℕ → α → ℝ≥0∞ := fun n x => g n x - f n x with hh
  have hhm : ∀ n, Measurable (h n) := fun n => (hg n).sub (hf n)
  have hhlim : ∀ᵐ x ∂ν, Tendsto (fun n => h n x) atTop (𝓝 (G x - F x)) := by
    filter_upwards [hfF, hgG, hGlt] with x h1 h2 h3
    exact ENNReal.Tendsto.sub h2 h1 (Or.inl h3.ne)
  have hlowh : ∫⁻ x, (G x - F x) ∂ν ≤ liminf (fun n => ∫⁻ x, h n x ∂ν) atTop := by
    calc ∫⁻ x, (G x - F x) ∂ν = ∫⁻ x, liminf (fun n => h n x) atTop ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hhlim] with x hx
          exact hx.liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le hhm
  have hsplit : ∀ n, ∫⁻ x, g n x ∂ν = ∫⁻ x, h n x ∂ν + ∫⁻ x, f n x ∂ν := by
    intro n
    rw [← lintegral_add_right _ (hf n)]
    refine lintegral_congr fun x => ?_
    simp only [hh]
    exact (tsub_add_cancel_of_le (hfg n x)).symm
  have hsplitG : ∫⁻ x, G x ∂ν = ∫⁻ x, (G x - F x) ∂ν + ∫⁻ x, F x ∂ν := by
    rw [← lintegral_add_right _ hF]
    refine lintegral_congr_ae ?_
    filter_upwards [hFG] with x hx
    exact (tsub_add_cancel_of_le hx).symm
  set A := ∫⁻ x, F x ∂ν
  set B := ∫⁻ x, (G x - F x) ∂ν
  set I := ∫⁻ x, G x ∂ν
  have hBfin : B ≠ ∞ := by
    intro hB; apply hGfin; rw [hsplitG, hB, top_add]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · exact eventually_lt_of_lt_liminf (lt_of_lt_of_le hc hlow)
  · have h1 : I < c + B := by
      rw [hsplitG, add_comm]; exact ENNReal.add_lt_add_right hBfin hc
    obtain ⟨d, hId, hdc⟩ := exists_between h1
    have hev : ∀ᶠ n in atTop, ∫⁻ x, g n x ∂ν < d := (tendsto_order.1 hint).2 d hId
    by_cases hdle : d ≤ c
    · filter_upwards [hev] with n hn
      rw [hsplit n] at hn
      exact lt_of_le_of_lt le_add_self (lt_of_lt_of_le hn hdle)
    · replace hdle := not_le.mp hdle
      have hdcB : d - c < B := by
        rw [add_comm] at hdc
        exact ENNReal.sub_lt_of_lt_add hdle.le hdc
      have hev2 : ∀ᶠ n in atTop, d - c < ∫⁻ x, h n x ∂ν :=
        eventually_lt_of_lt_liminf (lt_of_lt_of_le hdcB hlowh)
      filter_upwards [hev, hev2] with n hn hn2
      rw [hsplit n] at hn
      have hbn : ∫⁻ x, h n x ∂ν ≠ ∞ := (lt_of_le_of_lt le_self_add hn).ne_top
      have : ∫⁻ x, h n x ∂ν + ∫⁻ x, f n x ∂ν < ∫⁻ x, h n x ∂ν + c := by
        calc _ < d := hn
          _ ≤ (d - c) + c := le_tsub_add
          _ ≤ ∫⁻ x, h n x ∂ν + c := by gcongr
      exact (ENNReal.add_lt_add_iff_left hbn).1 this


/-- The uniform law on `(0,1)`. -/
abbrev unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩

/-- The quantile function (generalized inverse of the distribution function). -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ cdf μ x} else 0

section quantile
variable (μ : Measure ℝ)

lemma quantile_set_nonempty {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    {x | u ≤ cdf μ x}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_order.1 (tendsto_cdf_atTop μ)).1 u hu.2).exists
  exact ⟨x, hx.le⟩

lemma quantile_set_bddBelow {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    BddBelow {x | u ≤ cdf μ x} := by
  obtain ⟨b, hb⟩ := (eventually_atBot.1 ((tendsto_order.1 (tendsto_cdf_atBot μ)).2 u hu.1))
  refine ⟨b, fun x hx => ?_⟩
  by_contra hlt
  exact absurd (hb x (not_le.mp hlt).le) (not_lt.mpr hx)

lemma quantile_le_iff {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  simp only [quantile, hu, ite_true]
  constructor
  · intro hle
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hrc : ContinuousWithinAt (cdf μ) (Ioi x) x :=
      ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self
    obtain ⟨y, hy1, hy2⟩ :=
      ((hrc.eventually (gt_mem_nhds hlt)).and self_mem_nhdsWithin).exists
    have : y ≤ sInf {x | u ≤ cdf μ x} := by
      refine le_csInf (quantile_set_nonempty μ hu) fun z hz => ?_
      by_contra hzy
      exact absurd (lt_of_le_of_lt (hz.trans (monotone_cdf μ (not_le.mp hzy).le)) hy1)
        (lt_irrefl _)
    exact absurd (hle.trans_lt hy2) (not_lt.mpr this)
  · intro hx
    exact csInf_le (quantile_set_bddBelow μ hu) hx

lemma quantile_lt_iff {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    x < quantile μ u ↔ cdf μ x < u := by
  rw [← not_le, quantile_le_iff μ hu, not_le]

lemma monotoneOn_quantile : MonotoneOn (quantile μ) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rw [quantile_le_iff μ hu]
  exact huv.trans ((quantile_le_iff μ hv _).1 le_rfl)

lemma measurable_quantile : Measurable (quantile μ) := by
  refine measurable_of_Iic fun x => ?_
  have : quantile μ ⁻¹' Iic x =
      (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {_u | (0 : ℝ) ≤ x}) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, quantile_le_iff μ hu]
    · simp [hu, quantile]
  rw [this]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

lemma map_quantile [IsProbabilityMeasure μ] : unif.map (quantile μ) = μ := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic,
    Measure.restrict_apply ((measurable_quantile μ) measurableSet_Iic), ← ofReal_cdf]
  have hset : quantile μ ⁻¹' Iic x ∩ Ioo 0 1 = Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, quantile_le_iff μ hu]
    · simp [hu]
  rw [hset]
  refine le_antisymm ?_ ?_
  · calc volume (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ≤ volume (Icc 0 (cdf μ x)) :=
          measure_mono fun u hu => ⟨hu.1.1.le, hu.2⟩
      _ = _ := by rw [Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal (cdf μ x) = volume (Ioo 0 (cdf μ x)) := by
          rw [Real.volume_Ioo, sub_zero]
      _ ≤ _ := measure_mono fun u (hu : u ∈ Ioo 0 (cdf μ x)) =>
          show u ∈ Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) from
            ⟨⟨hu.1, hu.2.trans_le (cdf_le_one μ x)⟩, hu.2.le⟩

end quantile

/-- Quantiles converge almost everywhere on `(0,1)` when distribution functions converge at
every continuity point of the limit. -/
lemma ae_tendsto_quantile (μs : ℕ → Measure ℝ) (μ : Measure ℝ)
    (h : ∀ x, ContinuousAt (cdf μ) x → Tendsto (fun n => cdf (μs n) x) atTop (𝓝 (cdf μ x))) :
    ∀ᵐ u ∂unif, Tendsto (fun n => quantile (μs n) u) atTop (𝓝 (quantile μ u)) := by
  have hcount := (monotoneOn_quantile μ).countable_not_continuousWithinAt
  have hdense : Dense {x | ContinuousAt (cdf μ) x} := by
    have := ((monotone_cdf μ).countable_not_continuousAt).dense_compl ℝ
    simpa only [compl_ofPred, not_not] using this
  have hae1 : ∀ᵐ u ∂unif, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hae2 : ∀ᵐ u ∂unif,
      u ∉ {u | u ∈ Ioo (0 : ℝ) 1 ∧ ¬ContinuousWithinAt (quantile μ) (Ioo 0 1) u} := by
    refine ae_restrict_of_ae ?_
    have h0 := hcount.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
    exact hu
  filter_upwards [hae1, hae2] with u hu hu2
  have hcont : ContinuousAt (quantile μ) u := by
    have : ContinuousWithinAt (quantile μ) (Ioo 0 1) u := by
      by_contra hc; exact hu2 ⟨hu, hc⟩
    exact this.continuousAt (isOpen_Ioo.mem_nhds hu)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hxc, hax, hxq⟩ := hdense.exists_between ha
    have hFx : cdf μ x < u := (quantile_lt_iff μ hu x).1 hxq
    filter_upwards [(tendsto_order.1 (h x hxc)).2 u hFx] with n hn
    exact hax.trans ((quantile_lt_iff (μs n) hu x).2 hn)
  · obtain ⟨v, hv1, hv2⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hb)).and (Ioo_mem_nhdsGT (show u < 1 from hu.2))).exists
    have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hv2.1, hv2.2⟩
    obtain ⟨y, hyc, hvy, hyb⟩ := hdense.exists_between hv1
    have hFy : u < cdf μ y := hv2.1.trans_le ((quantile_le_iff μ hvI y).1 hvy.le)
    filter_upwards [(tendsto_order.1 (h y hyc)).1 u hFy] with n hn
    exact lt_of_le_of_lt ((quantile_le_iff (μs n) hu y).2 hn.le) hyb


/-! ### Couplings and the Wasserstein distance -/

/-- `π` is a coupling of `μ` and `ν`: a measure on `ℝ × ℝ` with marginals `μ` and `ν`. -/
def IsCoupling (μ ν : Measure ℝ) (π : Measure (ℝ × ℝ)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The Kantorovich–Monge–Wasserstein coupling distance of order `p`:
`W_p(μ,ν) = inf { (∫ |x-y|^p dπ(x,y))^(1/p) : π coupling of μ and ν }`, valued in `[0,∞]`. -/
def wasserstein (p : ℝ) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (ℝ × ℝ)) (_ : IsCoupling μ ν π), (∫⁻ z, ‖z.1 - z.2‖ₑ ^ p ∂π) ^ (1 / p)

lemma IsCoupling.isProbabilityMeasure {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (h : IsCoupling μ ν π) : IsProbabilityMeasure π := by
  have := Measure.map_apply measurable_fst MeasurableSet.univ (μ := π)
  rw [h.1, preimage_univ, measure_univ] at this
  exact ⟨this.symm⟩

lemma isCoupling_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling μ ν (μ.prod ν) := by
  simp [IsCoupling, Measure.map_fst_prod, Measure.map_snd_prod]

lemma cost_eq_eLpNorm {p : ℝ} (hp : 0 < p) (π : Measure (ℝ × ℝ)) :
    (∫⁻ z, ‖z.1 - z.2‖ₑ ^ p ∂π) ^ (1 / p) =
      eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal p) π := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (by fun_prop), ENNReal.toReal_ofReal hp.le]

lemma moment_eq_eLpNorm {p : ℝ} (hp : 0 < p) (ν : Measure ℝ) :
    ∫⁻ x, ‖x‖ₑ ^ p ∂ν = eLpNorm (fun x : ℝ => x) (ENNReal.ofReal p) ν ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (by fun_prop), ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']

lemma exists_coupling_le (p : ℝ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ π, IsCoupling μ ν π ∧ (∫⁻ z, ‖z.1 - z.2‖ₑ ^ p ∂π) ^ (1 / p) ≤ wasserstein p μ ν + ε := by
  by_cases hW : wasserstein p μ ν = ∞
  · exact ⟨μ.prod ν, isCoupling_prod μ ν, by rw [hW, top_add]; exact le_top⟩
  · obtain ⟨π, hπ⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hW hε)
    obtain ⟨hc, hlt⟩ := iInf_lt_iff.1 hπ
    exact ⟨π, hc, hlt.le⟩

lemma wasserstein_le {p : ℝ} {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)} (h : IsCoupling μ ν π) :
    wasserstein p μ ν ≤ (∫⁻ z, ‖z.1 - z.2‖ₑ ^ p ∂π) ^ (1 / p) :=
  iInf₂_le π h

/-! ### Wasserstein convergence implies weak convergence and convergence of moments -/

section direct
variable {p : ℝ} (hp : 1 ≤ p) (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)]
  (μ : Measure ℝ) [IsProbabilityMeasure μ] (π : ℕ → Measure (ℝ × ℝ))
  (hπ : ∀ n, IsCoupling (μs n) μ (π n))
  (he : Tendsto (fun n => eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal p) (π n))
    atTop (𝓝 0))
include hp hπ he

omit [IsProbabilityMeasure μ] in
lemma tendsto_integral_lipschitz_of_couplings (f : ℝ → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (C : ℝ) (hC : ∀ x y, dist (f x) (f y) ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have : ∀ n, IsProbabilityMeasure (π n) := fun n => (hπ n).isProbabilityMeasure
  have hfm : Measurable f := hf.continuous.measurable
  have hb : ∀ x, ‖f x‖ ≤ ‖f 0‖ + C := fun x => by
    have := hC x 0; rw [dist_eq_norm] at this
    calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hint1 : ∀ n, Integrable (fun z : ℝ × ℝ => f z.1) (π n) := fun n =>
    Integrable.of_bound (hfm.comp measurable_fst).aestronglyMeasurable _
      (ae_of_all _ fun z => hb z.1)
  have hint2 : ∀ n, Integrable (fun z : ℝ × ℝ => f z.2) (π n) := fun n =>
    Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable _
      (ae_of_all _ fun z => hb z.2)
  have hdiff : ∀ n, ∫ x, f x ∂μs n - ∫ x, f x ∂μ = ∫ z, (f z.1 - f z.2) ∂(π n) := by
    intro n
    rw [integral_sub (hint1 n) (hint2 n)]
    congr 1
    · rw [← (hπ n).1, integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable]
    · rw [← (hπ n).2, integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable]
  have hbound : ∀ n, edist (∫ x, f x ∂μs n) (∫ x, f x ∂μ) ≤
      (L : ℝ≥0∞) * eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal p) (π n) := by
    intro n
    rw [edist_eq_enorm_sub, hdiff n]
    calc ‖∫ z, (f z.1 - f z.2) ∂(π n)‖ₑ ≤ ∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂(π n) :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z, (L : ℝ≥0∞) * ‖z.1 - z.2‖ₑ ∂(π n) := by
          refine lintegral_mono fun z => ?_
          have := hf.edist_le_mul z.1 z.2
          simpa only [edist_eq_enorm_sub] using this
      _ = (L : ℝ≥0∞) * eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) 1 (π n) := by
          rw [lintegral_const_mul _ (by fun_prop),
            eLpNorm_one_eq_lintegral_enorm (by fun_prop)]
      _ ≤ _ := by
          gcongr
          exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp)
  rw [tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun n => (L : ℝ≥0∞) *
      eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal p) (π n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul he (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
    hbound

lemma weak_of_couplings :
    ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let νs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μs n, inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hT : Tendsto νs atTop (𝓝 ν) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro f ⟨C, hC⟩ ⟨L, hL⟩
    exact tendsto_integral_lipschitz_of_couplings hp μs μ π hπ he f L hL C hC
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hT
  rintro f hf ⟨C, hC⟩
  exact hT (BoundedContinuousFunction.ofNormedAddCommGroup f hf C
    (fun x => by simpa only [Real.norm_eq_abs] using hC x))

omit [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ] in
lemma moment_tendsto_of_couplings (hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂μ ≠ ∞) :
    Tendsto (fun n => ∫⁻ x, ‖x‖ₑ ^ p ∂μs n) atTop (𝓝 (∫⁻ x, ‖x‖ₑ ^ p ∂μ)) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using hp
  set A := eLpNorm (fun x : ℝ => x) (ENNReal.ofReal p) μ
  set a := fun n => eLpNorm (fun x : ℝ => x) (ENNReal.ofReal p) (μs n)
  set e := fun n => eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal p) (π n)
  have hA : A ≠ ∞ := by
    intro h; apply hμ
    rw [moment_eq_eLpNorm hp0]; change A ^ p = ∞; rw [h, ENNReal.top_rpow_of_pos hp0]
  have ha : ∀ n, a n = eLpNorm (fun z : ℝ × ℝ => z.1) (ENNReal.ofReal p) (π n) := by
    intro n
    simp only [a]
    rw [← (hπ n).1, eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]
    rfl
  have hA' : ∀ n, A = eLpNorm (fun z : ℝ × ℝ => z.2) (ENNReal.ofReal p) (π n) := by
    intro n
    simp only [A]
    rw [← (hπ n).2, eLpNorm_map_measure (by fun_prop) measurable_snd.aemeasurable]
    rfl
  have hup : ∀ n, a n ≤ A + e n := by
    intro n
    rw [ha n, hA' n, add_comm]
    have := eLpNorm_add_le (μ := π n) (f := fun z : ℝ × ℝ => z.1 - z.2)
      (g := fun z : ℝ × ℝ => z.2) hp1
    simpa only [Pi.add_def, sub_add_cancel] using this
  have hlow : ∀ n, A ≤ a n + e n := by
    intro n
    rw [ha n, hA' n, add_comm]
    have := eLpNorm_add_le (μ := π n) (f := fun z : ℝ × ℝ => z.2 - z.1)
      (g := fun z : ℝ × ℝ => z.1) hp1
    have hc : eLpNorm (fun z : ℝ × ℝ => z.2 - z.1) (ENNReal.ofReal p) (π n) = e n :=
      eLpNorm_sub_comm _ _ _ _
    simpa only [Pi.add_def, sub_add_cancel, hc] using this
  have hat : Tendsto a atTop (𝓝 A) := by
    have h1 : Tendsto (fun n => A - e n) atTop (𝓝 A) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds he (Or.inl hA)
    have h2 : Tendsto (fun n => A + e n) atTop (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).add he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
      (fun n => tsub_le_iff_right.2 (hlow n)) hup
  simp only [moment_eq_eLpNorm hp0]
  exact ((ENNReal.continuous_rpow_const (y := p)).tendsto A).comp hat

end direct


/-! ### The quantile coupling: the converse -/

lemma lintegral_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ) :
    ∫⁻ u, ‖quantile ν u‖ₑ ^ q ∂unif = ∫⁻ x, ‖x‖ₑ ^ q ∂ν := by
  calc ∫⁻ u, ‖quantile ν u‖ₑ ^ q ∂unif = ∫⁻ x, ‖x‖ₑ ^ q ∂(unif.map (quantile ν)) :=
        (lintegral_map (f := fun x : ℝ => ‖x‖ₑ ^ q) (by fun_prop) (measurable_quantile ν)).symm
    _ = _ := by rw [map_quantile]

lemma unif_real_quantile_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (y : ℝ) :
    unif.real {u | quantile ν u ≤ y} = cdf ν y := by
  calc unif.real {u | quantile ν u ≤ y} = (unif.map (quantile ν)).real (Iic y) := by
        rw [map_measureReal_apply (measurable_quantile ν) measurableSet_Iic]; rfl
    _ = _ := by rw [map_quantile, cdf_eq_real]

section converse
variable (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)]
  (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (hweak : ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ)))
include hweak

lemma ae_tendsto_quantile_of_weak :
    ∀ᵐ u ∂unif, Tendsto (fun n => quantile (μs n) u) atTop (𝓝 (quantile μ u)) := by
  have hTD : TendstoInDistribution (fun n => quantile (μs n)) atTop (quantile μ)
      (fun _ => unif) unif := by
    rw [(source_law_convergence_definition unif unif _ _
      (fun n => (measurable_quantile _).aemeasurable) (measurable_quantile μ).aemeasurable).2]
    simpa only [map_quantile] using hweak
  have hcdf := (source_law_convergence_iff_cdf unif unif _ _
    (fun n => measurable_quantile _) (measurable_quantile μ)).1 hTD
  simp only [unif_real_quantile_le] at hcdf
  exact ae_tendsto_quantile μs μ hcdf

variable {p : ℝ} (hp : 1 ≤ p) (hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂μ ≠ ∞)
  (hmom : Tendsto (fun n => ∫⁻ x, ‖x‖ₑ ^ p ∂μs n) atTop (𝓝 (∫⁻ x, ‖x‖ₑ ^ p ∂μ)))
include hp hμ hmom

lemma tendsto_quantile_cost :
    Tendsto (fun n => ∫⁻ u, ‖quantile (μs n) u - quantile μ u‖ₑ ^ p ∂unif) atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hae := ae_tendsto_quantile_of_weak μs μ hweak
  set c : ℝ≥0∞ := 2 ^ (p - 1)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have key := lintegral_tendsto_of_le_of_tendsto (ν := unif)
    (f := fun n u => ‖quantile (μs n) u - quantile μ u‖ₑ ^ p)
    (g := fun n u => c * (‖quantile (μs n) u‖ₑ ^ p + ‖quantile μ u‖ₑ ^ p))
    (F := fun _ => 0) (G := fun u => c * (‖quantile μ u‖ₑ ^ p + ‖quantile μ u‖ₑ ^ p))
    (fun n => by have := measurable_quantile (μs n); have := measurable_quantile μ; fun_prop)
    (fun n => by have := measurable_quantile (μs n); have := measurable_quantile μ; fun_prop)
    measurable_const
    (by have := measurable_quantile μ; fun_prop)
    (fun n u => (ENNReal.rpow_le_rpow (enorm_sub_le) hp0.le).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp))
    (by
      filter_upwards [hae] with u hu
      have h1 := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp (hu.sub_const (quantile μ u)))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] using h1)
    (by
      filter_upwards [hae] with u hu
      have h1 := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hu)
      exact ENNReal.Tendsto.const_mul (h1.add tendsto_const_nhds) (Or.inr hc))
    (by
      have hm := measurable_quantile μ
      have hsplit : ∀ n, ∫⁻ u, c * (‖quantile (μs n) u‖ₑ ^ p + ‖quantile μ u‖ₑ ^ p) ∂unif =
          c * (∫⁻ x, ‖x‖ₑ ^ p ∂μs n + ∫⁻ x, ‖x‖ₑ ^ p ∂μ) := by
        intro n
        have := measurable_quantile (μs n)
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_quantile, lintegral_quantile]
      have hlim : ∫⁻ u, c * (‖quantile μ u‖ₑ ^ p + ‖quantile μ u‖ₑ ^ p) ∂unif =
          c * (∫⁻ x, ‖x‖ₑ ^ p ∂μ + ∫⁻ x, ‖x‖ₑ ^ p ∂μ) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_quantile]
      simp only [hsplit, hlim]
      exact ENNReal.Tendsto.const_mul (hmom.add tendsto_const_nhds) (Or.inr hc))
    (by
      have hm := measurable_quantile μ
      rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
        lintegral_quantile]
      exact ENNReal.mul_ne_top hc (ENNReal.add_ne_top.2 ⟨hμ, hμ⟩))
  simpa using key

lemma wasserstein_tendsto_of_weak_of_moment :
    Tendsto (fun n => wasserstein p (μs n) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hcost := tendsto_quantile_cost μs μ hweak hp hμ hmom
  set Φ : ℕ → ℝ → ℝ × ℝ := fun n u => (quantile (μs n) u, quantile μ u)
  have hΦ : ∀ n, Measurable (Φ n) := fun n =>
    (measurable_quantile _).prodMk (measurable_quantile μ)
  have hcoup : ∀ n, IsCoupling (μs n) μ (unif.map (Φ n)) := by
    intro n
    constructor
    · rw [Measure.map_map measurable_fst (hΦ n)]
      exact map_quantile (μs n)
    · rw [Measure.map_map measurable_snd (hΦ n)]
      exact map_quantile μ
  have hle : ∀ n, wasserstein p (μs n) μ ≤
      (∫⁻ u, ‖quantile (μs n) u - quantile μ u‖ₑ ^ p ∂unif) ^ (1 / p) := by
    intro n
    refine (wasserstein_le (hcoup n)).trans_eq ?_
    rw [lintegral_map (by fun_prop) (hΦ n)]
  have hlim : Tendsto (fun n => (∫⁻ u, ‖quantile (μs n) u - quantile μ u‖ₑ ^ p ∂unif) ^ (1 / p))
      atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hcost
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le) hle

omit hp in
lemma moments_tendsto_of_weak_of_moment {q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) :
    Tendsto (fun n => ∫⁻ x, ‖x‖ₑ ^ q ∂μs n) atTop (𝓝 (∫⁻ x, ‖x‖ₑ ^ q ∂μ)) := by
  have hae := ae_tendsto_quantile_of_weak μs μ hweak
  have hm := measurable_quantile μ
  have key := lintegral_tendsto_of_le_of_tendsto (ν := unif)
    (f := fun n u => ‖quantile (μs n) u‖ₑ ^ q)
    (g := fun n u => 1 + ‖quantile (μs n) u‖ₑ ^ p)
    (F := fun u => ‖quantile μ u‖ₑ ^ q) (G := fun u => 1 + ‖quantile μ u‖ₑ ^ p)
    (fun n => by have := measurable_quantile (μs n); fun_prop)
    (fun n => by have := measurable_quantile (μs n); fun_prop)
    (by fun_prop) (by fun_prop)
    (fun n u => by
      rcases le_or_gt ‖quantile (μs n) u‖ₑ 1 with h | h
      · exact (ENNReal.rpow_le_one h hq0).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h.le hqp).trans le_add_self)
    (by
      filter_upwards [hae] with u hu
      exact ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hu))
    (by
      filter_upwards [hae] with u hu
      exact tendsto_const_nhds.add (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hu)))
    (by
      have hsplit : ∀ n, ∫⁻ u, (1 + ‖quantile (μs n) u‖ₑ ^ p) ∂unif =
          1 + ∫⁻ x, ‖x‖ₑ ^ p ∂μs n := by
        intro n
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_quantile]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_quantile]
      simp only [hsplit]
      exact tendsto_const_nhds.add hmom)
    (by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_quantile]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hμ⟩)
  simpa only [lintegral_quantile] using key

end converse


end ProSto.Basics.WassersteinSource

namespace ProSto.Basics
open WassersteinSource

/-- The coupling distance `W_p(μ,ν)` is finite when `μ` and `ν` have finite absolute moments of
order `p ≥ 1` (the product coupling has finite cost, by Minkowski). -/
theorem source_wasserstein_ne_top {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂μ ≠ ∞) (hν : ∫⁻ x, ‖x‖ₑ ^ p ∂ν ≠ ∞) :
    wasserstein p μ ν ≠ ∞ := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hfin : ∀ ρ : Measure ℝ, ∫⁻ x, ‖x‖ₑ ^ p ∂ρ ≠ ∞ →
      eLpNorm (fun x : ℝ => x) (ENNReal.ofReal p) ρ ≠ ∞ := by
    intro ρ h htop; apply h
    rw [moment_eq_eLpNorm hp0, htop, ENNReal.top_rpow_of_pos hp0]
  refine ne_top_of_le_ne_top ?_ (wasserstein_le (isCoupling_prod μ ν))
  rw [cost_eq_eLpNorm hp0]
  refine ne_top_of_le_ne_top ?_ (eLpNorm_sub_le (f := fun z : ℝ × ℝ => z.1)
    (g := fun z : ℝ × ℝ => z.2) (μ := μ.prod ν) (p := ENNReal.ofReal p) (by simpa using hp))
  have h1 : eLpNorm (fun z : ℝ × ℝ => z.1) (ENNReal.ofReal p) (μ.prod ν) =
      eLpNorm (fun x : ℝ => x) (ENNReal.ofReal p) μ := by
    have hc : (μ.prod ν).map Prod.fst = μ := (isCoupling_prod μ ν).1
    conv_rhs => rw [← hc]
    rw [eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]
    rfl
  have h2 : eLpNorm (fun z : ℝ × ℝ => z.2) (ENNReal.ofReal p) (μ.prod ν) =
      eLpNorm (fun x : ℝ => x) (ENNReal.ofReal p) ν := by
    have hc : (μ.prod ν).map Prod.snd = ν := (isCoupling_prod μ ν).2
    conv_rhs => rw [← hc]
    rw [eLpNorm_map_measure (by fun_prop) measurable_snd.aemeasurable]
    rfl
  rw [h1, h2]
  exact ENNReal.add_ne_top.2 ⟨hfin μ hμ, hfin ν hν⟩

/-- **Source claim** (`ch-rappels.tex`, lines 218–222): on the real line, for `p ≥ 1` and a
limit law with a finite absolute moment of order `p`, convergence for the
Kantorovich–Monge–Wasserstein coupling distance `W_p` is exactly convergence in law
(bounded continuous tests) reinforced by convergence of the absolute moments up to order `p`
(equivalently, of order `p` itself). -/
theorem source_wasserstein_convergence_iff_law_and_moments {p : ℝ} (hp : 1 ≤ p)
    (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂μ ≠ ∞) :
    (Tendsto (fun n => wasserstein p (μs n) μ) atTop (𝓝 0) ↔
      ((∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
          Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))) ∧
        ∀ q : ℝ, 0 ≤ q → q ≤ p →
          Tendsto (fun n => ∫⁻ x, ‖x‖ₑ ^ q ∂μs n) atTop (𝓝 (∫⁻ x, ‖x‖ₑ ^ q ∂μ)))) ∧
    (Tendsto (fun n => wasserstein p (μs n) μ) atTop (𝓝 0) ↔
      ((∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
          Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))) ∧
        Tendsto (fun n => ∫⁻ x, ‖x‖ₑ ^ p ∂μs n) atTop (𝓝 (∫⁻ x, ‖x‖ₑ ^ p ∂μ)))) := by
  have hdir : Tendsto (fun n => wasserstein p (μs n) μ) atTop (𝓝 0) →
      ((∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
          Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))) ∧
        Tendsto (fun n => ∫⁻ x, ‖x‖ₑ ^ p ∂μs n) atTop (𝓝 (∫⁻ x, ‖x‖ₑ ^ p ∂μ))) := by
    intro hW
    have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
    choose π hπc hπle using fun n : ℕ =>
      exists_coupling_le p (μs n) μ (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    have he : Tendsto (fun n => eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) (ENNReal.ofReal p) (π n))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun n : ℕ => wasserstein p (μs n) μ + (n : ℝ≥0∞)⁻¹)
          atTop (𝓝 0) := by
        simpa using hW.add ENNReal.tendsto_inv_nat_nhds_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun n => bot_le) (fun n => ?_)
      rw [← cost_eq_eLpNorm hp0]
      exact hπle n
    exact ⟨weak_of_couplings hp μs μ π hπc he, moment_tendsto_of_couplings hp μs μ π hπc he hμ⟩
  have hconv : ((∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
          Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))) ∧
        Tendsto (fun n => ∫⁻ x, ‖x‖ₑ ^ p ∂μs n) atTop (𝓝 (∫⁻ x, ‖x‖ₑ ^ p ∂μ))) →
      Tendsto (fun n => wasserstein p (μs n) μ) atTop (𝓝 0) := fun h =>
    wasserstein_tendsto_of_weak_of_moment μs μ h.1 hp hμ h.2
  refine ⟨⟨fun hW => ⟨(hdir hW).1, fun q hq0 hqp =>
      moments_tendsto_of_weak_of_moment μs μ (hdir hW).1 hμ (hdir hW).2 hq0 hqp⟩,
    fun h => hconv ⟨h.1, h.2 p (by linarith) le_rfl⟩⟩, ⟨hdir, hconv⟩⟩

/-- Random-variable form: `Xₙ → X` in law (Mathlib's `TendstoInDistribution`; `Xₙ` on `(Ω,P)`,
`X` on `(Ω',Q)`) together with `E|Xₙ|^q → E|X|^q` for all `0 ≤ q ≤ p` (equivalently for `q = p`)
is equivalent to `W_p(law Xₙ, law X) → 0`, when `p ≥ 1` and `E|X|^p < ∞`. -/
theorem source_wasserstein_convergence_iff_law_and_moments_rv {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : ℝ} (hp : 1 ≤ p)
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ) (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z Q)
    (hZp : ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂Q ≠ ∞) :
    (Tendsto (fun n => wasserstein p (P.map (X n)) (Q.map Z)) atTop (𝓝 0) ↔
      (TendstoInDistribution X atTop Z (fun _ => P) Q ∧
        ∀ q : ℝ, 0 ≤ q → q ≤ p →
          Tendsto (fun n => ∫⁻ ω, ‖X n ω‖ₑ ^ q ∂P) atTop (𝓝 (∫⁻ ω, ‖Z ω‖ₑ ^ q ∂Q)))) ∧
    (Tendsto (fun n => wasserstein p (P.map (X n)) (Q.map Z)) atTop (𝓝 0) ↔
      (TendstoInDistribution X atTop Z (fun _ => P) Q ∧
        Tendsto (fun n => ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) atTop (𝓝 (∫⁻ ω, ‖Z ω‖ₑ ^ p ∂Q)))) := by
  have hmX : ∀ n (q : ℝ), ∫⁻ x, ‖x‖ₑ ^ q ∂(P.map (X n)) = ∫⁻ ω, ‖X n ω‖ₑ ^ q ∂P := fun n q =>
    lintegral_map' (f := fun x : ℝ => ‖x‖ₑ ^ q) (by fun_prop) (hX n)
  have hmZ : ∀ q : ℝ, ∫⁻ x, ‖x‖ₑ ^ q ∂(Q.map Z) = ∫⁻ ω, ‖Z ω‖ₑ ^ q ∂Q := fun q =>
    lintegral_map' (f := fun x : ℝ => ‖x‖ₑ ^ q) (by fun_prop) hZ
  have hμ : ∫⁻ x, ‖x‖ₑ ^ p ∂(Q.map Z) ≠ ∞ := by rwa [hmZ]
  have hmain := source_wasserstein_convergence_iff_law_and_moments hp
    (fun n => P.map (X n)) (Q.map Z) hμ
  rw [(source_law_convergence_definition P Q X Z hX hZ).2]
  simp only [hmX, hmZ] at hmain
  exact hmain

end ProSto.Basics
