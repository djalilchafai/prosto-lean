import ProSto.Brownian.SourcePlanarFirstVisitBound

/-! Divergence of planar return mass forces a hit after each deterministic
cutoff when the first-visit transition bounds have the same leading coefficient. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Brownian

theorem planar_certain_visit_after_cutoff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → Set Ω) (hm : ∀ n, MeasurableSet (A n))
    (c : ℝ) (hc : 0<c)
    (hl : ∀ q : ℝ, 0<q → q<1 → ∀ᶠ n : ℕ in atTop, (q*c)/(n+1:ℝ) ≤ P.real (A n))
    (hu : ∀ M k j : ℕ, let S := fun n => A (M+n)
      P.real (disjointed S k ∩ S (k+(j+1))) ≤ P.real (disjointed S k)*(c/(j+1:ℝ))) :
    ∀ M : ℕ, P.real (⋃ n, A (M+n)) = 1 := by
  intro M
  let p := P.real (⋃ n, A (M+n))
  have hp : 0 ≤ p := measureReal_nonneg
  apply le_antisymm (measureReal_le_one)
  by_contra! hp1
  obtain ⟨q,hpq,hq⟩ := exists_between hp1
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hl q (hp.trans_lt hpq) hq)
  let L := max M K
  have hmass : P.real (⋃ n, A (L+n)) ≤ p := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    obtain ⟨n,hn⟩ := mem_iUnion.mp hω
    exact mem_iUnion.mpr ⟨L+n-M,(by rw [show M+(L+n-M)=L+n by dsimp [L];omega];exact hn)⟩
  have harmonic_lower (N : ℕ) : q*c*(planarHarmonic N-planarHarmonic L) ≤
      ∑ n ∈ Finset.range N, P.real (A (L+n)) := by
    have hmono : planarHarmonic N ≤ planarHarmonic (L+N) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    have he : planarHarmonic (L+N)-planarHarmonic L = ∑ n ∈ Finset.range N, 1/((L+n:ℕ)+1:ℝ) := by
      simp only [planarHarmonic,Finset.sum_range_add,add_sub_cancel_left]
    calc
      _ ≤ q*c*(planarHarmonic (L+N)-planarHarmonic L) := mul_le_mul_of_nonneg_left
        (sub_le_sub_right hmono _) (mul_nonneg (hp.trans hpq.le) hc.le)
      _ = ∑ n ∈ Finset.range N, (q*c)/((L+n:ℕ)+1:ℝ) := by simp only [he,Finset.mul_sum,div_eq_mul_inv,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun n _ => hK _ ((Nat.le_max_right M K).trans (Nat.le_add_right L n)))
  have bound (N : ℕ) : (q-p)*c*planarHarmonic N ≤ p+q*c*planarHarmonic L := by
    have hx := planar_first_visit_upper P (fun n => A (L+n)) (fun n => hm _) c hc.le N (hu L)
    have hnon : 0 ≤ planarHarmonic N := Finset.sum_nonneg (fun i _ => by positivity)
    have hz := hx.trans (mul_le_mul_of_nonneg_right hmass (by positivity))
    nlinarith only [harmonic_lower N,hz]
  have hpos := mul_pos (sub_pos.mpr hpq) hc
  have hbig := (planarHarmonic_tendsto.eventually
    (eventually_gt_atTop ((p+q*c*planarHarmonic L)/((q-p)*c)))).exists
  obtain ⟨n,hn⟩ := hbig
  exact (not_lt_of_ge (bound n)) (by simpa [mul_comm] using (div_lt_iff₀ hpos).mp hn)

end ProSto.Brownian
