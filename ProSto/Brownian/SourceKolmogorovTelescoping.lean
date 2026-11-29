import ProSto.Brownian.SourceKolmogorovFloorCeiling

/-! Finite dyadic telescopes and their ordered limits at points of continuity.
These are the telescopes of the lower and upper chains printed in the source. -/
open Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Brownian

/-- On the unit interval, a dyadic point is a point of some finite dyadic grid. -/
def KolmogorovDyadicPoint (s : unitInterval) : Prop :=
  ∃ m i : ℕ, i ≤ 2^m ∧ (s:ℝ) = kolmogorovGridPoint m i

/-- Both chains fix a dyadic point from its grid level onwards. -/
theorem kolmogorov_dyadic_stabilization (s : unitInterval) (hs : KolmogorovDyadicPoint s) :
    ∃ m : ℕ, ∀ k ≥ m, kolmogorovFloorPoint k s = s ∧ kolmogorovCeilPoint k s = s := by
  obtain ⟨m,i,_,he⟩ := hs
  refine ⟨m,fun k hk => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hs' : (s:ℝ)*2^(m+r) = ((i*2^r:ℕ):ℝ) := by
    rw [he]
    simp only [kolmogorovGridPoint,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have hpt : kolmogorovGridPoint (m+r) (i*2^r) = s := by
    rw [he]
    simp only [kolmogorovGridPoint,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    field_simp
  simp only [kolmogorovFloorPoint,kolmogorovCeilPoint,kolconFloorIndex,kolmogorovCeilIndex,
    hs',Nat.floor_natCast,Nat.ceil_natCast,hpt,and_self]

private theorem floor_telescope {E : Type*} [AddCommGroup E] (f : ℝ → E)
    (s : unitInterval) (n m : ℕ) :
    (∑ k ∈ Finset.range m, (f (kolmogorovFloorPoint (n+k) s) -
      f (kolmogorovFloorPoint (n+k+1) s))) =
      f (kolmogorovFloorPoint n s) - f (kolmogorovFloorPoint (n+m) s) := by
  simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun k => f (kolmogorovFloorPoint (n+k) s)) m

private theorem ceil_telescope {E : Type*} [AddCommGroup E] (f : ℝ → E)
    (t : unitInterval) (n m : ℕ) :
    (∑ k ∈ Finset.range m, (f (kolmogorovCeilPoint (n+k+1) t) -
      f (kolmogorovCeilPoint (n+k) t))) =
      f (kolmogorovCeilPoint (n+m) t) - f (kolmogorovCeilPoint n t) := by
  simpa [Nat.add_assoc] using Finset.sum_range_sub (fun k => f (kolmogorovCeilPoint (n+k) t)) m

/-- On dyadic endpoints the ordered finite sums attain exactly the two
displayed differences, and all subsequent terms in each sum vanish. -/
theorem kolmogorov_dyadic_finite_telescopes {E : Type*} [AddCommGroup E] (f : ℝ → E)
    (s t : unitInterval) (hs : KolmogorovDyadicPoint s) (ht : KolmogorovDyadicPoint t) (n : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N,
      (∑ k ∈ Finset.range m, (f (kolmogorovFloorPoint (n+k) s) -
        f (kolmogorovFloorPoint (n+k+1) s))) = f (kolmogorovFloorPoint n s) - f s ∧
      (∑ k ∈ Finset.range m, (f (kolmogorovCeilPoint (n+k+1) t) -
        f (kolmogorovCeilPoint (n+k) t))) = f t - f (kolmogorovCeilPoint n t) ∧
      f (kolmogorovFloorPoint (n+m) s) - f (kolmogorovFloorPoint (n+m+1) s) = 0 ∧
      f (kolmogorovCeilPoint (n+m+1) t) - f (kolmogorovCeilPoint (n+m) t) = 0 := by
  obtain ⟨a,ha⟩ := kolmogorov_dyadic_stabilization s hs
  obtain ⟨b,hb⟩ := kolmogorov_dyadic_stabilization t ht
  refine ⟨max a b,fun m hm => ?_⟩
  have h₁ := (ha (n+m) (by omega)).1
  have h₂ := (ha (n+m+1) (by omega)).1
  have h₃ := (hb (n+m) (by omega)).2
  have h₄ := (hb (n+m+1) (by omega)).2
  simp only [floor_telescope,ceil_telescope,h₁,h₂,h₃,h₄,sub_self,and_self]

/-- At arbitrary ordered endpoints, continuity just at the two endpoints
suffices for convergence of the ordered partial sums to the displayed values. -/
theorem kolmogorov_continuous_endpoint_telescopes {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (s t : unitInterval) (hst : s < t) (hs : ContinuousAt f (s:ℝ))
    (ht : ContinuousAt f (t:ℝ)) (n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.range m, (f (kolmogorovFloorPoint (n+k) s) -
      f (kolmogorovFloorPoint (n+k+1) s))) atTop (𝓝 (f (kolmogorovFloorPoint n s)-f s)) ∧
    Tendsto (fun m => ∑ k ∈ Finset.range m, (f (kolmogorovCeilPoint (n+k+1) t) -
      f (kolmogorovCeilPoint (n+k) t))) atTop (𝓝 (f t-f (kolmogorovCeilPoint n t))) := by
  obtain ⟨_,_,_,_,hf,hc⟩ := kolmogorov_dyadic_floor_ceiling_brackets s t hst
  have hN : Tendsto (fun m : ℕ => n+m) atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
  have h₁ := hs.tendsto.comp (hf.comp hN)
  have h₂ := ht.tendsto.comp (hc.comp hN)
  simpa only [floor_telescope,ceil_telescope,Function.comp_def] using
    And.intro ((tendsto_const_nhds (x := f (kolmogorovFloorPoint n s))).sub h₁)
      (h₂.sub (tendsto_const_nhds (x := f (kolmogorovCeilPoint n t))))

/-- The intermediate values in the displayed decomposition occur in this order. -/
theorem kolmogorov_floor_ceiling_decomposition {E : Type*} [AddCommGroup E]
    (f : ℝ → E) (s t : unitInterval) (n : ℕ) :
    f (t:ℝ) - f (s:ℝ) = (f t - f (kolmogorovCeilPoint n t)) +
      (f (kolmogorovCeilPoint n t) - f (kolmogorovFloorPoint n s)) +
      (f (kolmogorovFloorPoint n s) - f s) := by abel

/-- The literal geometric sum and Hölder constant from the floor/ceiling
decomposition. Only the countable family of edge bounds is used. -/
theorem kolmogorov_dyadic_geometric_modulus {E : Type*} [PseudoMetricSpace E]
    (f : ℝ → E) (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hEdge : ∀ n i, i < 2^n → dist (f (kolmogorovGridPoint n i))
      (f (kolmogorovGridPoint n (i+1))) ≤ C*((1/2:ℝ)^γ)^n)
    (s t : unitInterval) (hst : s < t) (hs : KolmogorovDyadicPoint s) (ht : KolmogorovDyadicPoint t)
    (n : ℕ) (hlo : 1/(2:ℝ)^(n+1) ≤ (t:ℝ)-s) (hhi : (t:ℝ)-s ≤ 1/(2:ℝ)^n) :
    let q := (1/2:ℝ)^γ
    let C' := (3+2*q/(1-q))*C
    dist (f (t:ℝ)) (f (s:ℝ)) ≤ 3*C*q^n + 2*∑' k : ℕ, C*q^(n+k+1) ∧
    3*C*q^n + 2*∑' k : ℕ, C*q^(n+k+1) = C'*q^n ∧
    C'*q^n ≤ 2^γ*C'*((t:ℝ)-s)^γ := by
  let q := (1/2:ℝ)^γ
  let C' := (3+2*q/(1-q))*C
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hseries : HasSum (fun k : ℕ => C*q^(n+k+1)) (C*q^n*q/(1-q)) := by
    convert (hasSum_geometric_of_lt_one hq hq').mul_left (C*q^n*q) using 1
    · ext k
      rw [pow_succ,pow_add]; ring
    · ring
  have hsum (m : ℕ) := hseries.summable.sum_le_tsum (Finset.range m) (fun i _ => mul_nonneg hC (pow_nonneg hq _))
  obtain ⟨a,ha⟩ := kolmogorov_dyadic_stabilization s hs
  obtain ⟨b,hb⟩ := kolmogorov_dyadic_stabilization t ht
  let M := max a b
  have hsf := (ha (n+M) (by dsimp [M]; omega)).1
  have htf := (hb (n+M) (by dsimp [M]; omega)).2
  obtain ⟨_,_,hmid,hsteps⟩ := kolmogorov_floor_ceiling_edge_estimates f C q hC hq hEdge s t hst.le n hhi
  have hleft := dist_le_range_sum_of_dist_le (f := fun k => f (kolmogorovFloorPoint (n+k) s)) M
    (d := fun k => C*q^(n+k+1)) (fun {k} _ => (hsteps (n+k)).1)
  have hright := dist_le_range_sum_of_dist_le (f := fun k => f (kolmogorovCeilPoint (n+k) t)) M
    (d := fun k => C*q^(n+k+1)) (fun {k} _ => (dist_comm ..).trans_le (hsteps (n+k)).2)
  rw [Nat.add_zero,hsf] at hleft
  rw [Nat.add_zero,htf,dist_comm] at hright
  have hdist := dist_triangle4 (f (t:ℝ)) (f (kolmogorovCeilPoint n t))
    (f (kolmogorovFloorPoint n s)) (f (s:ℝ))
  change _ ≤ 3*C*q^n + 2*∑' k : ℕ, C*q^(n+k+1) ∧
    3*C*q^n+2*∑' k : ℕ, C*q^(n+k+1) = C'*q^n ∧ C'*q^n ≤ 2^γ*C'*((t:ℝ)-s)^γ
  refine ⟨by linarith [hsum M],by rw [hseries.tsum_eq]; dsimp [C']; ring,?_⟩
  have hp : 1/(2:ℝ)^n ≤ 2*((t:ℝ)-s) := by
    have hr : 1/(2:ℝ)^(n+1) = (1/(2:ℝ)^n)/2 := by rw [pow_succ]; ring
    rw [hr] at hlo
    linarith
  have hbase : q^n = (1/(2:ℝ)^n)^γ := by
    change ((1/2:ℝ)^γ)^n = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),mul_comm,
      Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤1/2)]
    simp
  have hreal := Real.rpow_le_rpow (by positivity) hp hγ.le
  rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst.le))] at hreal
  have hpos : 0 ≤ C' := mul_nonneg (add_nonneg (by norm_num) (div_nonneg (by positivity) (sub_nonneg.mpr hq'.le))) hC
  rw [hbase]
  nlinarith [mul_le_mul_of_nonneg_left hreal hpos]

end ProSto.Brownian
