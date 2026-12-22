module

public import Supplement.SelectedMiddleRootTiltOneComponent

/-! The one-component estimate in the selected layer theorem follows from
the centered twelve-term star kernel on a single directed triangle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots
open Passive Resummed.Prices
variable {p : ℕ} [Fact p.Prime]

/-- The six centered features in the coefficient-matrix part of (L1).
The constant 6q is the exact row of these twelve signed monomials. -/
def LeadingStarBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) triangle).Nonempty) (f g : T p → ℝ),
    let μ := graphLaw triangle hn
    let r := 1/Real.sqrt (p:ℝ)
    |kernelForm μ μ (fun x y => Masks.leading x y-6*(1/(p:ℝ))) f g|≤
      Layer.kappa*(1+5*r)*r*nrm μ f*nrm μ g

/-- The complete norm needed for a single component after adjoining its
constant and nonstar terms. -/
def ComponentNormBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hn : (injLabellings (ZMod p) triangle).Nonempty) (f g : T p → ℝ),
    let μ := graphLaw triangle hn
    let r := 1/Real.sqrt (p:ℝ)
    |kernelForm μ μ (fun x y => phi x y-1) f g|≤
      lead Layer.kappa (Layer.dMu (1/(p:ℝ))) r*r*nrm μ f*nrm μ g

theorem component_form (h3 : p%4=3) (h : LeadingStarBound p)
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (f g : T p → ℝ) :
    let μ := graphLaw triangle hn
    let r := 1/Real.sqrt (p:ℝ)
    |kernelForm μ μ (fun x y => phi x y-1) f g|≤
      lead Layer.kappa (Layer.dMu (1/(p:ℝ))) r*r*nrm μ f*nrm μ g := by
  let μ := graphLaw triangle hn
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  have hq : 0≤q := by dsimp only [q]; positivity
  have hr : r^2=q := by unfold r q; rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_pow]
  have hc : |kernelForm μ μ (fun _ _ => 6*q*(1:ℝ)) f g|≤6*q*nrm μ f*nrm μ g := by
    rw [kernelForm_smul,Layer.kernelForm_const_one,abs_mul,abs_of_nonneg (by positivity : 0≤6*q),abs_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (abs_expect_le_nrm μ f) (abs_expect_le_nrm μ g)
      (abs_nonneg _) (nrm_nonneg _ _)) (by positivity)).trans_eq
    ring
  have he : (fun x y : T p => phi x y-1) = fun x y =>
      (Masks.leading x y-6*q)+6*q*(1:ℝ)+Masks.nonstar x y := by
    funext x y; rw [Masks.phi_decomposition h3]; ring
  dsimp only
  rw [he,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add (h hn f g) hc)) (Masks.nonstar_form h3 hn f g)).trans_eq
  change Layer.kappa*(1+5*r)*r*nrm μ f*nrm μ g+6*q*nrm μ f*nrm μ g+
    51*Layer.dMu q*q*nrm μ f*nrm μ g=lead Layer.kappa (Layer.dMu q) r*r*nrm μ f*nrm μ g
  unfold lead b
  rw [←hr]; ring

def firstIndex : Fin 3 → Fin 3 := ![0,2,1]
def secondIndex : Fin 3 → Fin 3 := ![2,0,1]

theorem swapped (a b c d : ZMod p) : pairScore (b,a) (d,c)=pairScore (a,b) (c,d) :=
  (score_swap_first (a,b) (d,c)).trans (score_swap (a,b) (c,d))

theorem score_chart (j : Fin 3) (x y : Chart (ZMod p)) :
    score j x y=productScore (firstIndex j) (secondIndex j) (charts x) (charts y) := by
  fin_cases j
  · rfl
  · exact swapped ((charts x).1 2) ((charts x).2 0) ((charts y).1 2) ((charts y).2 0)
  · rfl

theorem chart_form {X Y : Type*} [Fintype X] [Fintype Y] (μ : FiniteLaw X) (ν : FiniteLaw Y)
    (e : X ≃ Y) (he : ∀ F : Y → ℝ, μ.expect (F ∘ e)=ν.expect F) (K : Y → Y → ℝ) {C : ℝ}
    (h : ∀ f g, |kernelForm ν ν K f g| ≤ C*nrm ν f*nrm ν g) (f g : X → ℝ) :
    |kernelForm μ μ (fun x y => K (e x) (e y)) f g|≤C*nrm μ f*nrm μ g := by
  have ex (F : X → ℝ) : μ.expect F=ν.expect (F ∘ e.symm) := by
    rw [←he]; simp only [Function.comp_def,e.symm_apply_apply]
  have norm (v : X → ℝ) : nrm μ v=nrm ν (v ∘ e.symm) := by
    unfold nrm ip; rw [ex]; rfl
  have form : kernelForm μ μ (fun x y => K (e x) (e y)) f g=kernelForm ν ν K (f ∘ e.symm) (g ∘ e.symm) := by
    rw [kernelForm_apply,kernelForm_apply,ex]
    apply ν.expect_congr; intro x
    simp only [Function.comp_apply,e.apply_symm_apply]
    rw [ex]; simp only [Function.comp_def,e.apply_symm_apply]
  rw [form,norm f,norm g]
  exact h _ _

/-- The one-component bilinear estimate in the actual half chart. Only the
leading-star submatrix on one triangle remains as an input to this price. -/
theorem one_component_of_form (h3 : p%4=3) (h : ComponentNormBound p)
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (j : Fin 3) (u : ℝ) (hu : 0≤u)
    (f g : Chart (ZMod p) → ℝ) :
    let μ := softLaw hn
    |kernelForm μ μ (oneComponent u j) f g|≤
      Resummed.onePrice u (1/(p:ℝ)) (1/Real.sqrt (p:ℝ))*nrm μ f*nrm μ g := by
  let μ := softLaw hn
  let t := graphLaw triangle (triangle_nonempty hn)
  let ν := t.product t
  let r := 1/Real.sqrt (p:ℝ)
  let q := 1/(p:ℝ)
  let C := lead Layer.kappa (Layer.dMu q) r*r
  have hq : 0≤q := by unfold q; positivity
  have hq1 : q<1 := (div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)).2
    (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hd := Layer.dMu_nonneg hq hq1
  have hr : 0≤r := by unfold r; positivity
  have hk : 0≤Layer.kappa := by unfold Layer.kappa; positivity
  have hC : 0≤C := by unfold C lead b; positivity
  let W (i k : Fin 3) (x y : TT p) := (phi x.1 y.1-1)*(1+u*productScore i k x y)^2
  let c := C*(1+2*u*r+u^2)
  have bound (i k : Fin 3) (F G : TT p → ℝ) : |kernelForm ν ν (W i k) F G| ≤ c*nrm ν F*nrm ν G :=
    weighted (by omega) (triangle_nonempty hn) i k u hu _ hC (h (triangle_nonempty hn)) F G
  let flip := (charts (F:=ZMod p)).trans (Equiv.prodComm _ _)
  have flipEx (F : TT p → ℝ) : μ.expect (F ∘ flip)=ν.expect F := by
    change μ.expect ((fun a => F a.swap) ∘ charts) = ν.expect F
    rw [soft_expect]; simp only [ν,t,FiniteLaw.expect_product]
    exact Cuts.expect_comm _ _ _
  let A (x y : Chart (ZMod p)) := W (firstIndex j) (secondIndex j) (charts x) (charts y)
  let B (x y : Chart (ZMod p)) := W (secondIndex j) (firstIndex j) (flip x) (flip y)
  have ha := chart_form μ ν charts (soft_expect hn) _ (bound (firstIndex j) (secondIndex j)) f g
  have hb := chart_form μ ν flip flipEx _ (bound (secondIndex j) (firstIndex j)) f g
  have he : oneComponent (p:=p) u j = fun x y => A x y+B x y := by
    funext x y
    have sw : productScore (secondIndex j) (firstIndex j) (flip x) (flip y) =
        productScore (firstIndex j) (secondIndex j) (charts x) (charts y) :=
      swapped ((charts x).1 (firstIndex j)) ((charts x).2 (secondIndex j))
        ((charts y).1 (firstIndex j)) ((charts y).2 (secondIndex j))
    unfold oneComponent tiltFactor A B W
    rw [sw,←score_chart,show (flip x).1=(charts x).2 from rfl,show (flip y).1=(charts y).2 from rfl]
    unfold phiEven phiOdd; ring
  dsimp only
  rw [he,Layer.kernelForm_add_kernel]
  apply (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq ?_)
  unfold Resummed.onePrice c C
  ring

theorem one_component (h3 : p%4=3) (h : LeadingStarBound p)
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (j : Fin 3) (u : ℝ) (hu : 0≤u)
    (f g : Chart (ZMod p) → ℝ) :
    let μ := softLaw hn
    |kernelForm μ μ (oneComponent u j) f g|≤
      Resummed.onePrice u (1/(p:ℝ)) (1/Real.sqrt (p:ℝ))*nrm μ f*nrm μ g :=
  one_component_of_form h3 (component_form h3 h) hn j u hu f g

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
