module

public import Supplement.SelectedMiddleRootTiltConditionedRow
public import Supplement.SelectedMiddleRootTiltStrictInsertion

/-! A physical triangle-level interface for the six selected individual-square
laws. The passive score factors, both unsigned collision deletions, and the
unweighted tensor square are charged by proofs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots
open Triangles Triangles.Passive Prices
variable {p : ℕ} [Fact p.Prime]

private theorem tensor_square {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : X → X → ℝ)
    (hs : ∀ x y,K x y=K y x) {C : ℝ} (hC : 0≤C)
    (h : ∀ f g, |kernelForm μ μ K f g|≤C*nrm μ f*nrm μ g) (f g : X×X → ℝ) :
    let ν := μ.product μ
    |kernelForm ν ν (fun x y => K x.1 y.1*K x.2 y.2) f g| ≤ C^2*nrm ν f*nrm ν g := by
  let ν := μ.product μ
  have ho (v : X → ℝ) : nrm μ (recOp μ K v)≤C*nrm μ v := by
    let V := recOp μ K v
    have hh := (le_abs_self _).trans (h V v)
    have he : kernelForm μ μ K V v=nrm μ V^2 := by rw [kernelForm_apply,nrm_sq_eq]; rfl
    rw [he] at hh
    by_contra! hn
    have hp : 0<nrm μ V := (mul_nonneg hC (nrm_nonneg μ v)).trans_lt hn
    nlinarith only [hh,mul_lt_mul_of_pos_right hn hp]
  have s := nrm_swapOp_le μ μ K hC ho (g ∘ Prod.swap)
  have ng : nrm ν (g ∘ Prod.swap)=nrm ν g := by
    unfold nrm ip
    simp only [ν,FiniteLaw.expect_product,Function.comp_apply,Prod.swap_prod_mk]
    exact congrArg Real.sqrt (Cuts.expect_comm _ _ _)
  have rep : recOp ν (fun x y => K x.1 y.1*K x.2 y.2) g=swapOp μ μ K (g ∘ Prod.swap) := by
    funext u; unfold recOp swapOp
    simp only [ν,FiniteLaw.expect_product,Function.comp_apply,Prod.swap_prod_mk]
    rw [Cuts.expect_comm]
    exact μ.expect_congr fun y => μ.expect_congr fun x => by rw [hs u.2 y]
  change |kernelForm ν ν _ f g|≤_
  rw [kernelForm_apply]
  change |ip ν f (recOp ν _ g)|≤_
  rw [rep]
  apply (abs_ip_le ν _ _).trans
  rw [ng] at s
  exact (mul_le_mul_of_nonneg_left s (nrm_nonneg _ _)).trans_eq (by ring)

/-- The unweighted part of the double-component term has exactly the square
of the single-component price. -/
theorem unweighted_two_of_form (h3 : p%4=3) (h : ComponentNormBound p)
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (f g : Chart (ZMod p) → ℝ) :
    let μ := softLaw hn
    let r := 1/Real.sqrt (p:ℝ)
    let q := 1/(p:ℝ)
    |kernelForm μ μ (fun x y => (phiEven x y-1)*(phiOdd x y-1)) f g|≤
      (lead Layer.kappa (Layer.dMu q) r)^2*q*nrm μ f*nrm μ g := by
  let t := graphLaw triangle (triangle_nonempty hn)
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let C := lead Layer.kappa (Layer.dMu q) r*r
  have hr : r^2=q := by unfold r q; rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_pow]
  have hq : 0≤q := by unfold q; positivity
  have hq1 : q<1 := (div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)).2
    (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hd := Layer.dMu_nonneg hq hq1
  have hk : 0≤Layer.kappa := by unfold Layer.kappa; positivity
  have hr0 : 0≤r := by unfold r; positivity
  have hC : 0≤C := by unfold C lead b; positivity
  have hs (x y : T p) : phi x y-1=phi y x-1 := congrArg (·-1) (phi_symmetric h3 x y)
  have est := chart_form (softLaw hn) (t.product t) charts (soft_expect hn) _ (tensor_square t
    (fun x y => phi x y-1) hs hC (h (triangle_nonempty hn))) f g
  apply est.trans_eq
  change C^2*_*_=(lead Layer.kappa (Layer.dMu q) r)^2*q*_*_
  simp only [C,mul_pow,hr]

theorem unweighted_two (h3 : p%4=3) (h : LeadingStarBound p)
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (f g : Chart (ZMod p) → ℝ) :
    let μ := softLaw hn
    let r := 1/Real.sqrt (p:ℝ)
    let q := 1/(p:ℝ)
    |kernelForm μ μ (fun x y => (phiEven x y-1)*(phiOdd x y-1)) f g|≤
      (lead Layer.kappa (Layer.dMu q) r)^2*q*nrm μ f*nrm μ g :=
  unweighted_two_of_form h3 (component_form h3 h) hn f g

/-- The centered leading-star estimate on one triangle suffices for all
the individual-square bilinear and row estimates at the same prime. -/
theorem componentEstimates_of_form (i : Fin 6) (hp : PartV.pieceStart (piece i)≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (h : ComponentNormBound p) :
    ComponentEstimates i p where
  one hn j := by
    have hu := (individual_parameters _ (selected_root i)).1
    exact one_component_of_form h3 h (L21.cut.half_nonempty hn) j _ (by exact_mod_cast hu)
  two hn j f g := by
    let μ := softLaw (L21.cut.half_nonempty hn)
    let u : ℝ := coefficient i
    have e : strictTwo (p:=p) u j = fun x y =>
        (phiEven x y-1)*(phiOdd x y-1)+scoreProduct u j x y := by
      funext x y; dsimp only [strictTwo,scoreProduct]; ring
    have hu := unweighted_two_of_form h3 h (L21.cut.half_nonempty hn) f g
    have hnn := (individual_parameters _ (selected_root i)).1
    have hi := score_product_bound h3 w (L21.cut.half_nonempty hn) j u (by dsimp only [u]; exact_mod_cast hnn) f g
    dsimp only
    rw [e,Layer.kernelForm_add_kernel]
    apply (abs_add_le _ _).trans ((add_le_add hu hi).trans_eq ?_)
    unfold twoPrice nn; ring
  oneRow hn j f _ := by
    obtain ⟨hu,_,hs⟩ := individual_parameters _ (selected_root i)
    exact one_row (hs.trans hp) h3 w hn j _ (by exact_mod_cast hu) f

theorem componentEstimates_of_triangle (i : Fin 6) (hp : PartV.pieceStart (piece i)≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (h : LeadingStarBound p) :
    ComponentEstimates i p :=
  componentEstimates_of_form i hp h3 w (component_form h3 h)

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

structure TriangleTwoLayerEstimates : Prop where
  chamber : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart i≤p → p<pieceStop i → AtPrime i .chamber p
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (Tilt.Resummed.piece j)≤p →
    p<pieceStop (Tilt.Resummed.piece j) → Tilt.Triangles.LeadingStarBound p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem componentTwoLayerEstimates_of_triangle (w : Target.Weil) (h : TriangleTwoLayerEstimates) : ComponentTwoLayerEstimates where
  chamber := h.chamber
  coherent := h.coherent
  individual := fun j p _ h3 hp hs => Tilt.Resummed.componentEstimates_of_triangle j hp h3
    (Labellings.weilBound_of_target w p (by omega)) (h.individual j p h3 hp hs)

end Sarkozy.RecordInduction.MiddleRoot
