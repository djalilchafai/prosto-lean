import ProSto.Basics.StableLevyM1PositiveValueScaling

/-! Actual graph order isomorphisms transport genuine parametrizations.
Continuity uses the derived compact order topology and actual coordinate
map, so no new graph-continuity interface is assumed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

@[ext] theorem StableLevyM1Parametrization.ext {x : StableLevyJ1Path}
    {p q : StableLevyM1Parametrization x} (h : p.curve = q.curve) : p = q := by
  cases p;cases q;cases h;rfl

def StableLevyM1Parametrization.mapOrderIso {x y : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (e : StableLevyM1CompletedGraph x ≃o StableLevyM1CompletedGraph y) :
    StableLevyM1Parametrization y where
  curve := e ∘ p.curve
  continuous := (stableLevyM1Graph_val_continuous y).comp (e.continuous.comp p.continuous_graph)
  monotone := e.monotone.comp p.monotone
  surjective := e.surjective.comp p.surjective

def stableLevyM1ParametrizationOrderEquiv {x y : StableLevyJ1Path}
    (e : StableLevyM1CompletedGraph x ≃o StableLevyM1CompletedGraph y) :
    StableLevyM1Parametrization x ≃ StableLevyM1Parametrization y where
  toFun p := p.mapOrderIso e
  invFun p := p.mapOrderIso e.symm
  left_inv p := by
    apply StableLevyM1Parametrization.ext
    funext t
    exact e.symm_apply_apply (p.curve t)
  right_inv p := by
    apply StableLevyM1Parametrization.ext
    funext t
    exact e.apply_symm_apply (p.curve t)

theorem stableLevyM1GraphValueScale_injective (c : ℝ) (hc : 0 < c) (x : StableLevyJ1Path) :
    Injective (stableLevyM1GraphValueScale c hc x) := by
  intro q r he
  have hv := congrArg StableLevyM1CompletedGraph.val he
  change (q.val.1,c*q.val.2) = (r.val.1,c*r.val.2) at hv
  have ht := congrArg Prod.fst hv
  have hz := congrArg Prod.snd hv
  change q.val.1 = r.val.1 at ht
  change c*q.val.2 = c*r.val.2 at hz
  apply StableLevyM1CompletedGraph.ext
  exact Prod.ext ht (mul_left_cancel₀ hc.ne' hz)

def stableLevyM1GraphValueScaleOrderIso (c : ℝ) (hc : 0 < c) (x : StableLevyJ1Path) :
    StableLevyM1CompletedGraph x ≃o StableLevyM1CompletedGraph (stableLevyM1ValueScale c x) :=
  StrictMono.orderIsoOfSurjective _
    ((stableLevyM1GraphValueScale_mono c hc x).strictMono_of_injective (stableLevyM1GraphValueScale_injective c hc x))
    (stableLevyM1GraphValueScale_surjective c hc x)

end ProSto.Basics
