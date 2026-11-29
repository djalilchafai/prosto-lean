import ProSto.Brownian.SourceKolmogorovMetricChaining
import Mathlib.Topology.EMetricSpace.PairReduction
import Mathlib.Order.Zorn

/-!
# Kolmogorov–Chentsov on a metric index space (corrected source v2)

Source: `ch-brownien.tex` (v2), proof of the Kolmogorov–Chentsov criterion, lines 1498–1547,
and its footnote, lines 1503–1505: « La preuve s'adapte à des champs aléatoires à valeurs dans
un espace polonais et indexés par un espace métrique séparable. »

The bare reading (any separable metric index) is false, see
`ProSto.Brownian.kolmogorov_separable_index_counterexample`. The corrected statement formalized
here (corrected source v2) adds the geometric hypothesis under which the dyadic chaining proof
adapts: the index `T` is a metric space whose balls satisfy a covering bound
`N(ball x R, r) ≤ K r^{-d}` for `0 < r ≤ 1` (such a `T` is separable), the values lie in a Polish
(complete separable metric) space `E`, and `E d(X_s,X_t)^p ≤ c d(s,t)^{d+ε}`. The conclusion is a
modification with continuous paths that are, for every `γ ∈ (0, ε/p)`, locally `γ`-Hölder and
`γ`-Hölder on every ball (with a constant depending on `ω`, `γ` and the ball).

* `ProSto.Brownian.kolmogorov_chentsov_metric_entropy`: the metric-entropy version.
* `ProSto.Brownian.kolmogorov_chentsov_field`: the case of random fields indexed by `ℝ^k`
  (sup metric) with exponent `k + ε`, the « champs aléatoires » of the footnote.

Proof (adaptation of the dyadic chaining of the course): the dyadic grids `𝒟_n` are replaced by
nested maximal `2^{-n}`-separated nets (Zorn); the union bound over neighbouring grid points is
replaced by Mathlib's pair reduction `EMetric.pair_reduction` (Krätschmer–Urusov), which keeps
the number of controlled pairs linear in the size of the net; Markov's inequality, the moment
hypothesis and Borel–Cantelli give an almost sure level from which all increments are small;
telescoping along the nets gives a Hölder bound on the countable dense set `⋃ₙ netₙ`; the
continuous modification is the limit along approximating net points, and the identification
`Y t = X t` a.s. uses `ProSto.Brownian.kolmogorov_metric_moment_stochastic_continuity`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Brownian.KCMetric

variable {T : Type*} [MetricSpace T]

/-- `r`-separated sets. -/
def Sep (r : ℝ) (A : Set T) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r ≤ dist x y

theorem Sep.mono {r r' : ℝ} {A : Set T} (h : Sep r A) (hr : r' ≤ r) : Sep r' A :=
  fun x hx y hy hxy => hr.trans (h x hx y hy hxy)

/-- Every separated set extends to a maximal one, which is then a net. -/
theorem exists_maximal_sep {r : ℝ} (hr : 0 < r) (A : Set T) (hA : Sep r A) :
    ∃ M, A ⊆ M ∧ Sep r M ∧ ∀ x : T, ∃ m ∈ M, dist x m < r := by
  obtain ⟨M, hAM, hmax⟩ := zorn_subset_nonempty {B : Set T | Sep r B} (by
    intro c hc hch _
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    obtain ⟨B, hB, hxB⟩ := hx
    obtain ⟨B', hB', hyB'⟩ := hy
    rcases hch.total hB hB' with h | h
    · exact hc hB' x (h hxB) y hyB' hxy
    · exact hc hB x hxB y (h hyB') hxy) A hA
  refine ⟨M, hAM, hmax.prop, fun x => ?_⟩
  by_contra hno
  push Not at hno
  have hins : insert x M ∈ {B : Set T | Sep r B} := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hno b hb
    · rw [dist_comm]; exact hno a ha
    · exact hmax.prop a ha b hb hab
  have hxM : x ∈ M := hmax.2 hins (subset_insert x M) (mem_insert x M)
  have := hno x hxM
  simp at this
  linarith

/-- A nested sequence of maximal `2^{-n}`-separated sets. -/
def netSeq (T : Type*) [MetricSpace T] : (n : ℕ) → {M : Set T // Sep ((1/2 : ℝ)^n) M}
  | 0 => ⟨Classical.choose (exists_maximal_sep (T := T) (by norm_num : (0:ℝ) < (1/2)^0) ∅
      (fun x hx => hx.elim)),
      (Classical.choose_spec (exists_maximal_sep (T := T) (by norm_num : (0:ℝ) < (1/2)^0) ∅
      (fun x hx => hx.elim))).2.1⟩
  | n+1 => ⟨Classical.choose (exists_maximal_sep (T := T) (by positivity : (0:ℝ) < (1/2)^(n+1))
      (netSeq T n).1 ((netSeq T n).2.mono (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_succ n)))),
      (Classical.choose_spec (exists_maximal_sep (T := T) (by positivity : (0:ℝ) < (1/2)^(n+1))
      (netSeq T n).1 ((netSeq T n).2.mono (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_succ n))))).2.1⟩

/-- The nets. -/
def net (T : Type*) [MetricSpace T] (n : ℕ) : Set T := (netSeq T n).1

theorem net_sep (n : ℕ) : Sep ((1/2 : ℝ)^n) (net T n) := (netSeq T n).2

theorem net_cover (n : ℕ) (x : T) : ∃ m ∈ net T n, dist x m < (1/2 : ℝ)^n := by
  cases n with
  | zero => exact (Classical.choose_spec (exists_maximal_sep (T := T)
      (by norm_num : (0:ℝ) < (1/2)^0) ∅ (fun x hx => hx.elim))).2.2 x
  | succ n => exact (Classical.choose_spec (exists_maximal_sep (T := T)
      (by positivity : (0:ℝ) < (1/2)^(n+1))
      (netSeq T n).1 ((netSeq T n).2.mono (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_succ n))))).2.2 x

theorem net_succ (n : ℕ) : net T n ⊆ net T (n+1) :=
  (Classical.choose_spec (exists_maximal_sep (T := T)
      (by positivity : (0:ℝ) < (1/2)^(n+1))
      (netSeq T n).1 ((netSeq T n).2.mono (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_succ n))))).1

theorem net_mono : Monotone (net T) := monotone_nat_of_le_succ net_succ

/-- Packing bound: the trace of a separated set on a ball is finite and bounded by the
covering number at half the scale. -/
theorem sep_inter_ball_card {r : ℝ} {A : Set T} (hA : Sep r A) (x₀ : T) (ρ : ℝ)
    (S : Finset T) (hS : Metric.ball x₀ ρ ⊆ ⋃ s ∈ S, Metric.ball s (r/2)) :
    (A ∩ Metric.ball x₀ ρ).Finite ∧ (A ∩ Metric.ball x₀ ρ).ncard ≤ S.card := by
  classical
  have hex : ∀ a ∈ A ∩ Metric.ball x₀ ρ, ∃ s ∈ S, a ∈ Metric.ball s (r/2) := by
    intro a ha
    have := hS ha.2
    simpa using this
  choose! g hgS hga using hex
  have hinj : InjOn g (A ∩ Metric.ball x₀ ρ) := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hA a ha.1 b hb.1 hne
    have h2 := hga a ha
    have h3 := hga b hb
    rw [hab] at h2
    rw [Metric.mem_ball] at h2 h3
    have := dist_triangle_right a b (g b)
    linarith
  refine ⟨Finite.of_finite_image ((S.finite_toSet).subset ?_) hinj, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hgS a ha
  · have := ncard_le_ncard_of_injOn g (t := (S : Set T)) hgS hinj
    simpa using this

/-! ## Deterministic chaining -/

section Chaining
variable {E : Type*} [MetricSpace E]

/-- Downward chaining from a fine net point to a coarse net point. -/
theorem chain_down (f : T → E) (x₀ : T) (R : ℝ) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (N : ℕ) (hgood : ∀ n ≥ N, ∀ u ∈ net T n, ∀ v ∈ net T n, dist x₀ u < R + 3 →
      dist x₀ v < R + 3 → dist u v ≤ 5 * (1/2 : ℝ)^n → dist (f u) (f v) ≤ 2 * w^n) :
    ∀ k n, N ≤ n → ∀ s ∈ net T (n+k), dist x₀ s < R + 1 →
      ∃ s' ∈ net T n, dist s s' < 2 * (1/2 : ℝ)^n ∧
        dist (f s) (f s') ≤ (2 * w / (1 - w)) * w^n := by
  have hA : 0 ≤ 2 * w / (1 - w) := div_nonneg (by linarith) (by linarith)
  intro k
  induction k with
  | zero =>
    intro n _ s hs _
    exact ⟨s, by simpa using hs, by simp, by simp; positivity⟩
  | succ k ih =>
    intro n hn s hs hsR
    have hs' : s ∈ net T ((n+1)+k) := by rwa [show n + 1 + k = n + (k+1) by omega]
    obtain ⟨s'', hs''M, hd'', hf''⟩ := ih (n+1) (by omega) s hs' hsR
    obtain ⟨s', hs'M, hd'⟩ := net_cover n s''
    have hpow : (1/2 : ℝ)^(n+1) = (1/2)^n / 2 := by ring
    have hpow1 : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos : (0:ℝ) < (1/2)^n := by positivity
    refine ⟨s', hs'M, ?_, ?_⟩
    · have := dist_triangle s s'' s'
      rw [hpow] at hd''
      linarith
    · have h1 : dist x₀ s'' < R + 3 := by
        have := dist_triangle x₀ s s''
        rw [hpow] at hd''
        linarith
      have h2 : dist x₀ s' < R + 3 := by
        have := dist_triangle x₀ s s''
        have := dist_triangle x₀ s'' s'
        rw [hpow] at hd''
        linarith
      have hg := hgood (n+1) (by omega) s'' hs''M s' (net_succ n hs'M) h1 h2
        (by rw [hpow]; linarith)
      have := dist_triangle (f s) (f s'') (f s')
      have hkey : (2 * w / (1 - w)) * w^(n+1) + 2 * w^(n+1) = (2 * w / (1 - w)) * w^n := by
        have : (1 - w) ≠ 0 := by linarith
        field_simp
        ring
      linarith

/-- Hölder bound on the union of the nets, at small distances, inside a ball. -/
theorem chain_holder (f : T → E) (x₀ : T) (R : ℝ) (γ : ℝ) (hγ : 0 < γ)
    (N : ℕ) (hgood : ∀ n ≥ N, ∀ u ∈ net T n, ∀ v ∈ net T n, dist x₀ u < R + 3 →
      dist x₀ v < R + 3 → dist u v ≤ 5 * (1/2 : ℝ)^n →
        dist (f u) (f v) ≤ 2 * ((1/2 : ℝ)^γ)^n) :
    ∀ s ∈ ⋃ m, net T m, ∀ t ∈ ⋃ m, net T m, dist x₀ s < R + 1 → dist x₀ t < R + 1 →
      dist s t ≤ (1/2 : ℝ)^N →
        dist (f s) (f t) ≤ ((2 * (2 * (1/2 : ℝ)^γ / (1 - (1/2)^γ)) + 2) * 2^γ) *
          dist s t ^ γ := by
  set w : ℝ := (1/2 : ℝ)^γ with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hA : 0 ≤ 2 * w / (1 - w) := div_nonneg (by linarith) (by linarith)
  intro s hs t ht hsR htR hst
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist s t) with h0 | hpos
  · rw [← h0, dist_eq_zero.mp h0.symm, dist_self]
    positivity
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hpos
    (hst.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  have hNn : N ≤ n := by
    by_contra h
    push Not at h
    have : (1/2 : ℝ)^N ≤ (1/2)^(n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    linarith
  obtain ⟨a, ha⟩ := mem_iUnion.mp hs
  obtain ⟨b, hb⟩ := mem_iUnion.mp ht
  have hsm : s ∈ net T (n + max a b) := net_mono (by omega) ha
  have htm : t ∈ net T (n + max a b) := net_mono (by omega) hb
  obtain ⟨s', hs'M, hds, hfs⟩ := chain_down f x₀ R w hw0 hw1 N hgood _ n hNn s hsm hsR
  obtain ⟨t', ht'M, hdt, hft⟩ := chain_down f x₀ R w hw0 hw1 N hgood _ n hNn t htm htR
  have hpow1 : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : dist x₀ s' < R + 3 := by
    have := dist_triangle x₀ s s'; linarith
  have h2 : dist x₀ t' < R + 3 := by
    have := dist_triangle x₀ t t'; linarith
  have h3 : dist s' t' ≤ 5 * (1/2 : ℝ)^n := by
    have := dist_triangle4 s' s t t'
    rw [dist_comm s' s] at this
    linarith
  have hg := hgood n hNn s' hs'M t' ht'M h1 h2 h3
  have htri := dist_triangle4 (f s) (f s') (f t') (f t)
  rw [dist_comm (f t') (f t)] at htri
  have hwn : w^n = ((1/2 : ℝ)^n)^γ := Real.rpow_pow_comm (by norm_num) γ n
  have hwn2 : w^n ≤ 2^γ * dist s t ^ γ := by
    rw [hwn]
    have : (1/2 : ℝ)^n = 2 * (1/2)^(n+1) := by ring
    rw [this, Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
  calc dist (f s) (f t) ≤ (2 * (2 * w / (1 - w)) + 2) * w^n := by nlinarith
    _ ≤ (2 * (2 * w / (1 - w)) + 2) * (2^γ * dist s t ^ γ) := by gcongr
    _ = _ := by ring

end Chaining

/-! ## Probabilistic chaining with pair reduction -/

theorem real_alg {h B Mr : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hM : 0 < Mr) (q γ p d : ℝ) :
    (B * h^(-d))^(Mr⁻¹) * (B * h^(-d)) * (Mr * 5 * h)^q / (h^γ)^p =
      (B^(Mr⁻¹) * B * (Mr * 5)^q) * h^(q - d - d / Mr - γ * p) := by
  have e1 : (B * h^(-d))^(Mr⁻¹) = B^(Mr⁻¹) * h^(-d * Mr⁻¹) := by
    rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hh.le]
  have e2 : (Mr * 5 * h)^q = (Mr * 5)^q * h^q := Real.mul_rpow (by positivity) hh.le
  have e3 : (h^γ)^p = h^(γ * p) := (Real.rpow_mul hh.le _ _).symm
  have e4 : h^(q - d - d / Mr - γ * p) = h^q * h^(-d) * h^(-d * Mr⁻¹) / h^(γ * p) := by
    rw [Real.rpow_sub hh, Real.rpow_sub hh, Real.rpow_sub hh, Real.rpow_neg hh.le,
      show -d * Mr⁻¹ = -(d / Mr) by ring, Real.rpow_neg hh.le]
    field_simp
  rw [e1, e2, e3, e4]
  have : h^(γ * p) ≠ 0 := by positivity
  field_simp

section Prob
variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]

/-- The bad event at level `n` on the ball of radius `ρ`. -/
def badEvent (X : T → Ω → E) (x₀ : T) (ρ w : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ u ∈ net T n, ∃ v ∈ net T n, dist x₀ u < ρ ∧ dist x₀ v < ρ ∧
    dist u v ≤ 5 * (1/2 : ℝ)^n ∧ 2 * w^n < dist (X u ω) (X v ω)}

theorem badEvent_bound (P : Measure Ω) (X : T → Ω → E) (d p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (c : ℝ≥0∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω) ^ p) P)
    (hbound : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ c * edist s t ^ q)
    (x₀ : T) (ρ Kρ : ℝ)
    (hcovρ : ∀ r ∈ Ioc (0:ℝ) 1, ∃ S : Finset T, (S.card : ℝ) ≤ Kρ * r^(-d) ∧
      Metric.ball x₀ ρ ⊆ ⋃ s ∈ S, Metric.ball s r)
    (γ : ℝ) (Mi : ℕ) (hMi : Mi ≠ 0) (n : ℕ) :
    P (badEvent X x₀ ρ ((1/2 : ℝ)^γ) n) ≤
      c * ENNReal.ofReal (((Kρ * 2^d)^((Mi:ℝ)⁻¹) * (Kρ * 2^d) * ((Mi:ℝ) * 5)^q) *
        ((1/2 : ℝ)^n)^(q - d - d / Mi - γ * p)) := by
  classical
  set h : ℝ := (1/2 : ℝ)^n with hh_def
  have hh : 0 < h := by positivity
  have hMr : (0:ℝ) < Mi := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMi)
  obtain ⟨S, hScard, hS⟩ := hcovρ ((1/2 : ℝ)^(n+1)) ⟨by positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hS' : Metric.ball x₀ ρ ⊆ ⋃ s ∈ S, Metric.ball s ((1/2 : ℝ)^n / 2) := by
    rwa [show (1/2 : ℝ)^n / 2 = (1/2)^(n+1) by ring]
  obtain ⟨hfin, hncard⟩ := sep_inter_ball_card (net_sep n) x₀ ρ S hS'
  set J : Finset T := hfin.toFinset with hJ_def
  set L : ℝ := Kρ * ((1/2 : ℝ)^(n+1))^(-d) with hL_def
  have hL_eq : L = Kρ * 2^d * h^(-d) := by
    rw [hL_def, hh_def, show (1/2 : ℝ)^(n+1) = (1/2)^n * (1/2) by ring,
      Real.mul_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/2),
      Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2), Real.one_rpow]
    simp only [one_div, inv_inv]
    ring
  have hJcard : (J.card : ℝ) ≤ L := by
    have h1 : J.card = (net T n ∩ Metric.ball x₀ ρ).ncard := by
      rw [hJ_def, Set.ncard_eq_toFinset_card _ hfin]
    rw [h1]
    exact (Nat.cast_le.mpr hncard).trans hScard
  have hL0 : 0 ≤ L := (Nat.cast_nonneg _).trans hJcard
  have hB0 : 0 ≤ Kρ * 2^d := by
    have : 0 < h^(-d) := by positivity
    rw [hL_eq] at hL0
    exact nonneg_of_mul_nonneg_left hL0 this
  set a : ℝ≥0∞ := ENNReal.ofReal (L^((Mi:ℝ)⁻¹)) with ha_def
  have hJa : (J.card : ℝ≥0∞) ≤ a ^ Mi := by
    rw [ha_def, ← ENNReal.ofReal_pow (by positivity), Real.rpow_inv_natCast_pow hL0 hMi,
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hJcard
  obtain ⟨K, hKJ, hKcard, hKdist, hKsup⟩ :=
    EMetric.pair_reduction (J := J) (a := a) (n := Mi) hJa (ENNReal.ofReal (5 * h)) E
  set w : ℝ := (1/2 : ℝ)^γ with hw_def
  set δ : ℝ≥0∞ := ENNReal.ofReal (w^n) with hδ_def
  have hw0 : 0 < w := by positivity
  have hwn : w^n = h^γ := Real.rpow_pow_comm (by norm_num) γ n
  -- inclusion of the bad event
  have hsub : badEvent X x₀ ρ w n ⊆
      ⋃ pr ∈ K, {ω | δ ≤ edist (X pr.1 ω) (X pr.2 ω)} := by
    intro ω ⟨u, hu, v, hv, hu0, hv0, huv, hbig⟩
    by_contra hno
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hno
    have huJ : u ∈ J := by rw [hJ_def, Finite.mem_toFinset]; exact ⟨hu, by simpa [dist_comm] using hu0⟩
    have hvJ : v ∈ J := by rw [hJ_def, Finite.mem_toFinset]; exact ⟨hv, by simpa [dist_comm] using hv0⟩
    have huv' : edist u v ≤ ENNReal.ofReal (5 * h) := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal huv
    have hsupK : (⨆ pr : K, edist (X pr.1.1 ω) (X pr.1.2 ω)) ≤ δ :=
      iSup_le fun pr => (hno pr.1 pr.2).le
    have hle := hKsup (fun t => X t ω)
    have h1 : edist (X u ω) (X v ω) ≤
        ⨆ (s : J) (t : { t : J // edist s t ≤ ENNReal.ofReal (5 * h)}),
          edist (X s ω) (X t ω) :=
      le_iSup_of_le (⟨u, huJ⟩ : J) (le_iSup_of_le ⟨⟨v, hvJ⟩, huv'⟩ le_rfl)
    have h2 : edist (X u ω) (X v ω) ≤ ENNReal.ofReal (2 * w^n) := by
      calc _ ≤ _ := h1
        _ ≤ _ := hle
        _ ≤ 2 * δ := by gcongr
        _ = _ := by rw [hδ_def, ENNReal.ofReal_mul (by norm_num)]; simp
    rw [edist_dist] at h2
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    linarith
  -- each pair
  have hpair : ∀ pr ∈ K, P {ω | δ ≤ edist (X pr.1 ω) (X pr.2 ω)} ≤
      c * ENNReal.ofReal ((Mi * 5 * h)^q) / δ^p := by
    intro pr hpr
    have hδ0 : δ ^ p ≠ 0 := by
      rw [hδ_def]; exact (ENNReal.rpow_pos (by simp; positivity) ENNReal.ofReal_ne_top).ne'
    have hδt : δ ^ p ≠ ∞ := by rw [hδ_def]; exact ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
    have hset : {ω | δ ≤ edist (X pr.1 ω) (X pr.2 ω)} =
        {ω | δ ^ p ≤ edist (X pr.1 ω) (X pr.2 ω) ^ p} := by
      ext ω; exact (ENNReal.rpow_le_rpow_iff hp).symm
    rw [hset]
    refine (meas_ge_le_lintegral_div (hm _ _) hδ0 hδt).trans ?_
    gcongr
    refine (hbound _ _).trans ?_
    gcongr
    calc edist pr.1 pr.2 ^ q ≤ ((Mi : ℝ≥0∞) * ENNReal.ofReal (5 * h)) ^ q := by
          gcongr; exact hKdist _ _ hpr
      _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, mul_assoc]
  calc P (badEvent X x₀ ρ w n)
      ≤ P (⋃ pr ∈ K, {ω | δ ≤ edist (X pr.1 ω) (X pr.2 ω)}) := measure_mono hsub
    _ ≤ ∑ pr ∈ K, P {ω | δ ≤ edist (X pr.1 ω) (X pr.2 ω)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ pr ∈ K, c * ENNReal.ofReal ((Mi * 5 * h)^q) / δ^p := Finset.sum_le_sum hpair
    _ = K.card * (c * ENNReal.ofReal ((Mi * 5 * h)^q) / δ^p) := by simp
    _ ≤ (a * J.card) * (c * ENNReal.ofReal ((Mi * 5 * h)^q) / δ^p) := by gcongr
    _ ≤ (ENNReal.ofReal (L^((Mi:ℝ)⁻¹)) * ENNReal.ofReal L) *
          (c * ENNReal.ofReal ((Mi * 5 * h)^q) / δ^p) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hJcard
    _ = c * ENNReal.ofReal (L^((Mi:ℝ)⁻¹) * L * (Mi * 5 * h)^q / (h^γ)^p) := by
        have hA : 0 ≤ L^((Mi:ℝ)⁻¹) := Real.rpow_nonneg hL0 _
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (mul_nonneg hA hL0),
          ENNReal.ofReal_mul hA, hδ_def, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, hwn]
        simp only [div_eq_mul_inv]
        ring
    _ = _ := by
        rw [hL_eq, real_alg hh hB0 hMr]
end Prob

section Prob2
variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]

/-- Borel–Cantelli along the bad events: almost surely, from some level on, all close
pairs of net points in the ball have small increments. -/
theorem core_ae (P : Measure Ω) (X : T → Ω → E) (d p ε : ℝ) (hp : 0 < p) (hd : 0 ≤ d)
    (hε : 0 < ε) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω) ^ p) P)
    (hbound : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ c * edist s t ^ (d + ε))
    (x₀ : T) (ρ Kρ : ℝ)
    (hcovρ : ∀ r ∈ Ioc (0:ℝ) 1, ∃ S : Finset T, (S.card : ℝ) ≤ Kρ * r^(-d) ∧
      Metric.ball x₀ ρ ⊆ ⋃ s ∈ S, Metric.ball s r)
    (γ : ℝ) (hγε : γ < ε / p) :
    ∀ᵐ ω ∂P, ∃ N, ∀ n ≥ N, ∀ u ∈ net T n, ∀ v ∈ net T n, dist x₀ u < ρ → dist x₀ v < ρ →
      dist u v ≤ 5 * (1/2 : ℝ)^n → dist (X u ω) (X v ω) ≤ 2 * ((1/2 : ℝ)^γ)^n := by
  have hgp : 0 < ε - γ * p := by
    have := (lt_div_iff₀ hp).mp hγε; linarith
  set Mi : ℕ := ⌈d / (ε - γ * p)⌉₊ + 1 with hMi_def
  have hMi : Mi ≠ 0 := by omega
  have hMr : (0:ℝ) < Mi := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hMi)
  have hdM : d / Mi < ε - γ * p := by
    rw [div_lt_iff₀ hMr]
    have h1 : d / (ε - γ * p) < Mi := by
      rw [hMi_def]; push_cast; exact (Nat.le_ceil _).trans_lt (by linarith)
    have := (div_lt_iff₀ hgp).mp h1
    linarith
  set η : ℝ := (d + ε) - d - d / Mi - γ * p with hη_def
  have hη : 0 < η := by rw [hη_def]; linarith
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ, (Kρ * 2^d)^((Mi:ℝ)⁻¹) * (Kρ * 2^d) * ((Mi:ℝ) * 5)^(d + ε) = G0 :=
    ⟨_, rfl⟩
  set θ : ℝ := (1/2 : ℝ)^η with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη
  have hb : ∀ n, P (badEvent X x₀ ρ ((1/2 : ℝ)^γ) n) ≤
      c * ENNReal.ofReal G0 * ENNReal.ofReal θ ^ n := by
    intro n
    refine (badEvent_bound P X d p (d + ε) hp (by linarith) c hm hbound x₀ ρ Kρ hcovρ γ Mi hMi n).trans
      (le_of_eq ?_)
    rw [← hη_def, ← Real.rpow_pow_comm (by norm_num), ← hθ, hG0, mul_assoc c,
      ← ENNReal.ofReal_pow hθ0]
    by_cases hG : 0 ≤ G0
    · rw [ENNReal.ofReal_mul hG]
    · have : G0 * θ^n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hG) (by positivity)
      rw [ENNReal.ofReal_of_nonpos this, ENNReal.ofReal_of_nonpos (le_of_not_ge hG)]
      simp
  have hsum : (∑' n, P (badEvent X x₀ ρ ((1/2 : ℝ)^γ) n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) ?_
    refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ?_).ne'
    exact ENNReal.ofReal_lt_one.mpr hθ1
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N, fun n hn u hu v hv hu0 hv0 huv => ?_⟩
  by_contra hbig
  exact hN n hn ⟨u, hu, v, hv, hu0, hv0, huv, lt_of_not_ge hbig⟩

end Prob2


theorem small_delta {C γ e b : ℝ} (hγ : 0 < γ) (he : 0 < e) (hb : 0 < b) :
    ∃ δ > 0, δ ≤ b ∧ ∀ x, 0 ≤ x → x ≤ δ → C * x^γ < e := by
  have ht : Tendsto (fun x : ℝ => C * x^γ) (𝓝 0) (𝓝 (C * 0^γ)) :=
    ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto).const_mul C
  rw [Real.zero_rpow hγ.ne', mul_zero] at ht
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.tendsto_nhds_nhds.mp ht e he
  refine ⟨min b (δ₀/2), lt_min hb (by linarith), min_le_left _ _, fun x hx0 hx => ?_⟩
  have hxδ : dist x 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    linarith [min_le_right b (δ₀/2)]
  have := hδ hxδ
  rw [Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

end ProSto.Brownian.KCMetric

namespace ProSto.Brownian
open KCMetric

variable {T : Type*} [MetricSpace T]

/-- **Kolmogorov–Chentsov on a metric index with a covering-number hypothesis**
(footnote of `ch-brownien.tex`, v2 lines 1503–1505, corrected source v2; proof adapted from the
dyadic chaining of lines 1498–1547). Index: a metric space whose balls `ball x R` are covered,
for every `0 < r ≤ 1`, by at most `K(x,R) r^{-d}` balls of radius `r`. Values: a Polish space.
Hypothesis: `E d(X_s,X_t)^p ≤ c d(s,t)^{d+ε}` with `p, ε > 0`, `c < ∞`. Conclusion: a
modification `Y` (same probability space) with measurable sections, continuous paths, and, for
every `γ ∈ (0, ε/p)` and every `ω`, paths locally `γ`-Hölder and `γ`-Hölder on every ball
(the analogue of « sur tout intervalle fini »). -/
theorem kolmogorov_chentsov_metric_entropy {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : T → Ω → E) (hX : ∀ t, Measurable (X t))
    (d p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (hcov : ∀ x : T, ∀ R > 0, ∃ K : ℝ, ∀ r ∈ Ioc (0:ℝ) 1, ∃ S : Finset T,
      (S.card : ℝ) ≤ K * r ^ (-d) ∧ Metric.ball x R ⊆ ⋃ s ∈ S, Metric.ball s r)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hbound : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ c * edist s t ^ (d + ε)) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧
      (∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) < ε / p → ∀ ω, ∀ x : T,
        ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C γ (fun t => Y t ω) U) ∧
      ∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) < ε / p → ∀ ω, ∀ x : T, ∀ R : ℝ,
        ∃ C : ℝ≥0, HolderOnWith C γ (fun t => Y t ω) (Metric.ball x R) := by
  classical
  rcases isEmpty_or_nonempty T with hT | ⟨⟨x₀⟩⟩
  · exact ⟨X, hX, fun t => ae_eq_refl _,
      fun ω => continuous_iff_continuousAt.mpr (fun x => isEmptyElim x),
      fun _ _ _ _ x => isEmptyElim x, fun _ _ _ _ x => isEmptyElim x⟩
  -- the covering exponent is nonnegative
  have hd : 0 ≤ d := by
    by_contra hneg
    push Not at hneg
    obtain ⟨K, hK⟩ := hcov x₀ 1 one_pos
    have hθ1 : (1/2 : ℝ)^(-d) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hθ1).const_mul K
    rw [mul_zero] at ht
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
    obtain ⟨S, hScard, hS⟩ := hK ((1/2 : ℝ)^m) ⟨by positivity,
      pow_le_one₀ (by norm_num) (by norm_num)⟩
    rw [← Real.rpow_pow_comm (by norm_num)] at hScard
    have hS0 : S = ∅ := by
      rw [← Finset.card_eq_zero]
      have : (S.card : ℝ) < 1 := hScard.trans_lt hm
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    have := hS (Metric.mem_ball_self one_pos)
    simp [hS0] at this
  have hq : 0 < d + ε := by linarith
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set e₀ : E := X x₀ ω₀
  have hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω) ^ p) P :=
    fun s t => (((hX s).edist (hX t)).pow_const p).aemeasurable
  -- exponents
  set γs : ℕ → ℝ := fun r => ε / p * ((r + 1) / (r + 2)) with hγs
  have hεp : 0 < ε / p := div_pos hε hp
  have hγs0 : ∀ r, 0 < γs r := fun r => by simp only [hγs]; positivity
  have hγs1 : ∀ r, γs r < ε / p := fun r => by
    simp only [hγs]
    have : ((r:ℝ) + 1) / (r + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  set D : Set T := ⋃ m, net T m
  -- almost sure good event
  have hgood : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ r : ℕ, ∃ N, ∀ n ≥ N, ∀ u ∈ net T n, ∀ v ∈ net T n,
      dist x₀ u < (R:ℝ) + 3 → dist x₀ v < (R:ℝ) + 3 → dist u v ≤ 5 * (1/2 : ℝ)^n →
        dist (X u ω) (X v ω) ≤ 2 * ((1/2 : ℝ)^(γs r))^n := by
    rw [ae_all_iff]; intro R
    rw [ae_all_iff]; intro r
    obtain ⟨K, hK⟩ := hcov x₀ ((R:ℝ) + 3) (by positivity)
    exact core_ae P X d p ε hp hd hε c hc hm hbound x₀ _ K hK (γs r) (hγs1 r)
  obtain ⟨G, hGae, hGm, hG⟩ := hgood.exists_measurable_mem
  -- Hölder bound on D for good ω
  have HD : ∀ ω ∈ G, ∀ R r : ℕ, ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ D, ∀ t ∈ D,
      dist x₀ s < (R:ℝ) + 1 → dist x₀ t < (R:ℝ) + 1 → dist s t ≤ (1/2 : ℝ)^N →
        dist (X s ω) (X t ω) ≤ C * dist s t ^ (γs r) := by
    intro ω hω R r
    obtain ⟨N, hN⟩ := hG ω hω R r
    have hw1 : (1/2 : ℝ)^(γs r) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (hγs0 r)
    refine ⟨N, _, ?_, chain_holder (fun t => X t ω) x₀ R (γs r) (hγs0 r) N hN⟩
    have : 0 ≤ 2 * (1/2 : ℝ)^(γs r) / (1 - (1/2)^(γs r)) :=
      div_nonneg (by positivity) (by linarith)
    positivity
  -- approximating sequences
  have hcov' : ∀ t : T, ∀ n : ℕ, ∃ m ∈ net T n, dist t m < (1/2 : ℝ)^n := fun t n => net_cover n t
  choose u huM hud using hcov'
  have huD : ∀ t n, u t n ∈ D := fun t n => mem_iUnion.mpr ⟨n, huM t n⟩
  have hut : ∀ t, Tendsto (u t) atTop (𝓝 t) := by
    intro t
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1))
    rw [dist_comm]; exact (hud t n).le
  -- Cauchy property
  have hcauchy : ∀ ω ∈ G, ∀ t, CauchySeq (fun n => X (u t n) ω) := by
    intro ω hω t
    obtain ⟨N, C, hC0, hC⟩ := HD ω hω ⌈dist x₀ t⌉₊ 0
    have htR : dist x₀ t < (⌈dist x₀ t⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans_lt (by linarith)
    have hev : ∀ᶠ n in atTop, dist x₀ (u t n) < (⌈dist x₀ t⌉₊ : ℝ) + 1 :=
      ((continuous_const.dist continuous_id).tendsto t |>.comp (hut t)).eventually
        (gt_mem_nhds htR)
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨δ, hδ, hδN, hδe⟩ := small_delta (C := C) (hγs0 0) he (by positivity : (0:ℝ) < (1/2)^N)
    obtain ⟨L₁, hL₁⟩ := Metric.cauchySeq_iff.mp (hut t).cauchySeq δ hδ
    refine ⟨max L₀ L₁, fun m hm n hn => ?_⟩
    have hmn := (hL₁ m (le_of_max_le_right hm) n (le_of_max_le_right hn)).le
    calc dist (X (u t m) ω) (X (u t n) ω) ≤ C * dist (u t m) (u t n) ^ (γs 0) :=
          hC _ (huD t m) _ (huD t n) (hL₀ m (le_of_max_le_left hm))
            (hL₀ n (le_of_max_le_left hn)) (hmn.trans hδN)
      _ < e := hδe _ dist_nonneg hmn
  -- the modification
  have : Nonempty E := ⟨e₀⟩
  let Y : T → Ω → E := fun t ω => if ω ∈ G then limUnder atTop (fun n => X (u t n) ω) else e₀
  have hYlim : ∀ ω ∈ G, ∀ t, Tendsto (fun n => X (u t n) ω) atTop (𝓝 (Y t ω)) := by
    intro ω hω t
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy ω hω t)
    simp only [Y, ite_eq_left hω]
    exact tendsto_nhds_limUnder ⟨l, hl⟩
  -- Hölder property
  have hHolder : ∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) < ε / p → ∀ ω, ∀ x : T,
      ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C γ (fun t => Y t ω) U := by
    intro γ hγ0 hγ ω x
    by_cases hω : ω ∉ G
    · refine ⟨univ, univ_mem, 0, fun y _ z _ => ?_⟩
      simp [Y, hω]
    push Not at hω
    -- choose r with γ ≤ γs r
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (γ : ℝ) ≤ γs r := by
      obtain ⟨r, hr⟩ := exists_nat_gt ((ε / p) / (ε / p - γ))
      refine ⟨r, ?_⟩
      have hpos : 0 < ε / p - γ := by linarith
      have h1 : (ε / p) < r * (ε / p - γ) := (div_lt_iff₀ hpos).mp hr
      simp only [hγs]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨N, C, hC0, hC⟩ := HD ω hω ⌈dist x₀ x⌉₊ r
    have hxR : dist x₀ x ≤ (⌈dist x₀ x⌉₊ : ℝ) := Nat.le_ceil _
    set ρ : ℝ := (1/2 : ℝ)^(N+2) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1/4 := by
      rw [hρ, pow_add]
      have : (1/2 : ℝ)^N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    refine ⟨Metric.ball x ρ, Metric.ball_mem_nhds x hρ0, C.toNNReal, fun y hy z hz => ?_⟩
    rw [Metric.mem_ball] at hy hz
    have hlim := (hYlim ω hω y).dist (hYlim ω hω z)
    have hlim2 : Tendsto (fun n => C * dist (u y n) (u z n) ^ (γs r)) atTop
        (𝓝 (C * dist y z ^ (γs r))) :=
      (((hut y).dist (hut z)).rpow_const (Or.inr (hγs0 r).le)).const_mul C
    have hev : ∀ᶠ n in atTop, dist (X (u y n) ω) (X (u z n) ω) ≤
        C * dist (u y n) (u z n) ^ (γs r) := by
      filter_upwards [eventually_ge_atTop (N+2)] with n hn
      have hn1 : (1/2 : ℝ)^n ≤ (1/2)^(N+2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hy' := hud y n
      have hz' := hud z n
      refine hC _ (huD y n) _ (huD z n) ?_ ?_ ?_
      · have := dist_triangle_right x₀ y x
        have := dist_triangle x₀ y (u y n)
        linarith
      · have := dist_triangle_right x₀ z x
        have := dist_triangle x₀ z (u z n)
        linarith
      · have h4 := dist_triangle4 (u y n) y z (u z n)
        have h5 := dist_triangle_right y z x
        rw [dist_comm (u y n) y] at h4
        have : (1/2 : ℝ)^(N+2) * 4 = (1/2)^N := by ring
        linarith
    have hYyz : dist (Y y ω) (Y z ω) ≤ C * dist y z ^ (γs r) :=
      le_of_tendsto_of_tendsto hlim hlim2 hev
    have hyz1 : dist y z ≤ 1 := by
      have := dist_triangle_right y z x; linarith
    have hYyz' : dist (Y y ω) (Y z ω) ≤ C * dist y z ^ (γ : ℝ) :=
      hYyz.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hyz1 γ.2 hr) hC0)
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg]
    show ENNReal.ofReal _ ≤ ENNReal.ofReal C * _
    rw [← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal hYyz'
  -- Hölder property on every ball (analogue of "sur tout intervalle fini")
  have hHolderBall : ∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) < ε / p → ∀ ω, ∀ x : T, ∀ R : ℝ,
      ∃ C : ℝ≥0, HolderOnWith C γ (fun t => Y t ω) (Metric.ball x R) := by
    intro γ hγ0 hγ ω x R
    by_cases hω : ω ∉ G
    · refine ⟨0, fun y _ z _ => ?_⟩
      simp [Y, hω]
    push Not at hω
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (γ : ℝ) ≤ γs r := by
      obtain ⟨r, hr⟩ := exists_nat_gt ((ε / p) / (ε / p - γ))
      refine ⟨r, ?_⟩
      have hpos : 0 < ε / p - γ := by linarith
      have h1 : (ε / p) < r * (ε / p - γ) := (div_lt_iff₀ hpos).mp hr
      simp only [hγs]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    set R' : ℕ := ⌈R + dist x₀ x⌉₊ with hR'
    have hball : Metric.ball x R ⊆ Metric.ball x₀ R' := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have := dist_triangle_right x₀ y x
      have : R + dist x₀ x ≤ (R' : ℝ) := Nat.le_ceil _
      rw [dist_comm]; linarith
    obtain ⟨N, C, hC0, hC⟩ := HD ω hω R' r
    have hγr0 := hγs0 r
    -- approximants stay in the larger ball
    have happ : ∀ y ∈ Metric.ball x₀ (R' : ℝ), ∀ n, dist x₀ (u y n) < (R' : ℝ) + 1 := by
      intro y hy n
      rw [Metric.mem_ball, dist_comm] at hy
      have := dist_triangle x₀ y (u y n)
      have := hud y n
      have : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    -- small scales
    have hsmall : ∀ y ∈ Metric.ball x₀ (R' : ℝ), ∀ z ∈ Metric.ball x₀ (R' : ℝ),
        dist y z ≤ (1/2 : ℝ)^(N+1) → dist (Y y ω) (Y z ω) ≤ C * dist y z ^ (γs r) := by
      intro y hy z hz hyz
      have hlim := (hYlim ω hω y).dist (hYlim ω hω z)
      have hlim2 : Tendsto (fun n => C * dist (u y n) (u z n) ^ (γs r)) atTop
          (𝓝 (C * dist y z ^ (γs r))) :=
        (((hut y).dist (hut z)).rpow_const (Or.inr hγr0.le)).const_mul C
      refine le_of_tendsto_of_tendsto hlim hlim2 ?_
      filter_upwards [eventually_ge_atTop (N+2)] with n hn
      have hn1 : (1/2 : ℝ)^n ≤ (1/2)^(N+2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      refine hC _ (huD y n) _ (huD z n) (happ y hy n) (happ z hz n) ?_
      have h4 := dist_triangle4 (u y n) y z (u z n)
      rw [dist_comm (u y n) y] at h4
      have := hud y n
      have := hud z n
      have e1 : (1/2 : ℝ)^(N+1) = (1/2)^N / 2 := by ring
      have e2 : (1/2 : ℝ)^(N+2) = (1/2)^N / 4 := by ring
      linarith
    -- boundedness through a finite net
    obtain ⟨K, hK⟩ := hcov x₀ ((R':ℝ) + 1) (by positivity)
    obtain ⟨S, -, hS⟩ := hK ((1/2 : ℝ)^(N+2)) ⟨by positivity,
      pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hS' : Metric.ball x₀ ((R':ℝ) + 1) ⊆ ⋃ s ∈ S, Metric.ball s ((1/2 : ℝ)^(N+1) / 2) := by
      rwa [show (1/2 : ℝ)^(N+1) / 2 = (1/2)^(N+2) by ring]
    obtain ⟨hfin, -⟩ := sep_inter_ball_card (net_sep (N+1)) x₀ ((R':ℝ) + 1) S hS'
    obtain ⟨B, hB⟩ := Metric.isBounded_iff.mp (hfin.image (fun m => X m ω)).isBounded
    have hmemF : ∀ y ∈ Metric.ball x₀ (R' : ℝ),
        X (u y (N+1)) ω ∈ (fun m => X m ω) '' (net T (N+1) ∩ Metric.ball x₀ ((R':ℝ) + 1)) := by
      intro y hy
      refine ⟨u y (N+1), ⟨huM y (N+1), ?_⟩, rfl⟩
      rw [Metric.mem_ball, dist_comm]; exact happ y hy (N+1)
    have hnear : ∀ y ∈ Metric.ball x₀ (R' : ℝ),
        dist (Y y ω) (X (u y (N+1)) ω) ≤ C * ((1/2 : ℝ)^N) ^ (γs r) := by
      intro y hy
      refine le_of_tendsto ((hYlim ω hω y).dist tendsto_const_nhds) ?_
      filter_upwards [eventually_ge_atTop (N+1)] with n hn
      have hn1 : (1/2 : ℝ)^n ≤ (1/2)^(N+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hd : dist (u y n) (u y (N+1)) ≤ (1/2 : ℝ)^N := by
        have := dist_triangle_left (u y n) (u y (N+1)) y
        have := hud y n
        have := hud y (N+1)
        have e1 : (1/2 : ℝ)^(N+1) = (1/2)^N / 2 := by ring
        linarith
      calc dist (X (u y n) ω) (X (u y (N+1)) ω)
          ≤ C * dist (u y n) (u y (N+1)) ^ (γs r) :=
            hC _ (huD y n) _ (huD y (N+1)) (happ y hy n) (happ y hy (N+1)) hd
        _ ≤ C * ((1/2 : ℝ)^N) ^ (γs r) := by
            gcongr
    set B' : ℝ := 2 * (C * ((1/2 : ℝ)^N) ^ (γs r)) + B with hB'
    have hlarge : ∀ y ∈ Metric.ball x₀ (R' : ℝ), ∀ z ∈ Metric.ball x₀ (R' : ℝ),
        dist (Y y ω) (Y z ω) ≤ B' := by
      intro y hy z hz
      have := dist_triangle4 (Y y ω) (X (u y (N+1)) ω) (X (u z (N+1)) ω) (Y z ω)
      have h1 := hnear y hy
      have h2 := hnear z hz
      rw [dist_comm] at h2
      have h3 := hB (hmemF y hy) (hmemF z hz)
      linarith
    set a : ℝ := (1/2 : ℝ)^(N+1) with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set Cf : ℝ := C + |B'| * a ^ (-(γ:ℝ)) with hCf
    have hCf0 : 0 ≤ Cf := by positivity
    refine ⟨Cf.toNNReal, fun y hy z hz => ?_⟩
    have hy' := hball hy
    have hz' := hball hz
    have hmain : dist (Y y ω) (Y z ω) ≤ Cf * dist y z ^ (γ : ℝ) := by
      have hpos1 : 0 ≤ C * dist y z ^ (γ : ℝ) := by positivity
      have hpos2 : 0 ≤ |B'| * a ^ (-(γ:ℝ)) * dist y z ^ (γ : ℝ) := by positivity
      rcases le_or_gt (dist y z) a with hsm | hlg
      · have h1 := hsmall y hy' z hz' hsm
        have h2 : dist y z ^ (γs r) ≤ dist y z ^ (γ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (hsm.trans ha1) γ.coe_nonneg hr
        rw [hCf]
        nlinarith
      · have h1 := hlarge y hy' z hz'
        have h2 : a ^ (γ:ℝ) ≤ dist y z ^ (γ : ℝ) :=
          Real.rpow_le_rpow ha0.le hlg.le γ.coe_nonneg
        have h3 : |B'| * a ^ (-(γ:ℝ)) * a ^ (γ:ℝ) = |B'| := by
          rw [Real.rpow_neg ha0.le, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
        have h4 : |B'| * a ^ (-(γ:ℝ)) * a ^ (γ:ℝ) ≤ |B'| * a ^ (-(γ:ℝ)) * dist y z ^ (γ : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h5 := le_abs_self B'
        rw [hCf]
        nlinarith
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg]
    show ENNReal.ofReal _ ≤ ENNReal.ofReal Cf * _
    rw [← ENNReal.ofReal_mul hCf0]
    exact ENNReal.ofReal_le_ofReal hmain
  refine ⟨Y, ?_, ?_, ?_, hHolder, hHolderBall⟩
  · -- measurability
    intro t
    let Z : ℕ → Ω → E := fun n ω => if ω ∈ G then X (u t n) ω else e₀
    have hZ : ∀ ω, Tendsto (fun n => Z n ω) atTop (𝓝 (Y t ω)) := by
      intro ω
      by_cases hω : ω ∈ G
      · simpa only [Z, ite_eq_left hω] using hYlim ω hω t
      · simp only [Z, Y, ite_eq_right hω]; exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable (f := Z)
      (fun n => (hX _).ite hGm measurable_const) (tendsto_pi_nhds.mpr hZ)
  · -- modification
    intro t
    have hconv := kolmogorov_metric_moment_stochastic_continuity P X p (d + ε) hp hq c hc hm
      hbound (u t) t (hut t)
    obtain ⟨ns, hns, hae⟩ := hconv.exists_seq_tendsto_ae
    filter_upwards [hGae, hae] with ω hω hlim'
    exact tendsto_nhds_unique ((hYlim ω hω t).comp hns.tendsto_atTop) hlim'
  · -- continuity
    intro ω
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨U, hU, C, hCU⟩ := hHolder ⟨ε / p / 2, by positivity⟩ (by
      change (0:ℝ) < ε / p / 2; positivity) (by change ε / p / 2 < ε / p; linarith) ω x
    exact (hCU.continuousOn (by change (0:ℝ) < ε / p / 2; positivity)).continuousAt hU

/-! ## Random fields indexed by `ℝ^k` -/

/-- Balls of `ℝ^k` (sup metric) satisfy the covering bound with exponent `k`. -/
theorem pi_ball_covering (k : ℕ) (x : Fin k → ℝ) (R : ℝ) (hR : 0 < R) :
    ∀ r ∈ Ioc (0:ℝ) 1, ∃ S : Finset (Fin k → ℝ),
      (S.card : ℝ) ≤ (2 * R + 1)^k * r ^ (-(k:ℝ)) ∧
        Metric.ball x R ⊆ ⋃ s ∈ S, Metric.ball s r := by
  classical
  intro r ⟨hr0, hr1⟩
  set m : ℕ := ⌊2 * R / r⌋₊ + 1 with hm
  let center : (Fin k → ℕ) → (Fin k → ℝ) := fun z i => x i - R + z i * r
  refine ⟨(Fintype.piFinset fun _ : Fin k => Finset.range m).image center, ?_, ?_⟩
  · have hcard : ((Fintype.piFinset fun _ : Fin k => Finset.range m).image center).card ≤ m^k := by
      refine Finset.card_image_le.trans ?_
      simp
    have hm_le : (m : ℝ) ≤ (2 * R + 1) / r := by
      rw [hm]; push_cast
      have h1 : (⌊2 * R / r⌋₊ : ℝ) ≤ 2 * R / r := Nat.floor_le (by positivity)
      have h2 : (1:ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
      calc (⌊2 * R / r⌋₊ : ℝ) + 1 ≤ 2 * R / r + 1 / r := by linarith
        _ = _ := by ring
    calc (((Fintype.piFinset fun _ : Fin k => Finset.range m).image center).card : ℝ)
        ≤ (m : ℝ)^k := by exact_mod_cast hcard
      _ ≤ ((2 * R + 1) / r)^k := by gcongr
      _ = (2 * R + 1)^k * r ^ (-(k:ℝ)) := by
        rw [div_pow, Real.rpow_neg hr0.le, Real.rpow_natCast, div_eq_mul_inv]
  · intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff hR] at hy
    have hyi : ∀ i, 0 < y i - x i + R ∧ y i - x i + R < 2 * R := by
      intro i
      have := hy i
      rw [Real.dist_eq, abs_lt] at this
      constructor <;> linarith
    let z : Fin k → ℕ := fun i => ⌊(y i - x i + R) / r⌋₊
    have hz : z ∈ Fintype.piFinset fun _ : Fin k => Finset.range m := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, hm, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hyi i).2.le hr0.le)
    refine mem_iUnion₂.mpr ⟨center z, Finset.mem_image_of_mem _ hz, ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr0]
    intro i
    have h0 : 0 ≤ (y i - x i + R) / r := (div_pos (hyi i).1 hr0).le
    have hf1 : (z i : ℝ) ≤ (y i - x i + R) / r := Nat.floor_le h0
    have hf2 : (y i - x i + R) / r < z i + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hr0] at hf1
    rw [div_lt_iff₀ hr0] at hf2
    simp only [center, Real.dist_eq, abs_lt]
    constructor <;> nlinarith

/-- **Kolmogorov–Chentsov for random fields indexed by `ℝ^k`** (sup metric), the case of
"champs aléatoires" in the footnote of `ch-brownien.tex`, v2 lines 1503–1505. -/
theorem kolmogorov_chentsov_field {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (Fin k → ℝ) → Ω → E)
    (hX : ∀ t, Measurable (X t)) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hbound : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ c * edist s t ^ ((k:ℝ) + ε)) :
    ∃ Y : (Fin k → ℝ) → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧
      (∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) < ε / p → ∀ ω, ∀ x : Fin k → ℝ,
        ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C γ (fun t => Y t ω) U) ∧
      ∀ γ : ℝ≥0, 0 < γ → (γ : ℝ) < ε / p → ∀ ω, ∀ x : Fin k → ℝ, ∀ R : ℝ,
        ∃ C : ℝ≥0, HolderOnWith C γ (fun t => Y t ω) (Metric.ball x R) :=
  kolmogorov_chentsov_metric_entropy P X hX k p ε hp hε
    (fun x R hR => ⟨_, pi_ball_covering k x R hR⟩) c hc hbound

end ProSto.Brownian
