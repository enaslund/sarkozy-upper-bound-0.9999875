module

public import Supplement.SelectedMiddleRootTiltComponents
public import Sarkozy.Extraction.KernelMultipliers
public import Sarkozy.ExtractionK.KernelBridge
public import Sarkozy.Spectral.GlueMatching

/-! Matching estimates for the 51 nonstar masks in the actual oriented-triangle
component of the selected L21 layer cut. The budget used here is the one used
by the published certificate, which prices every mask at `dMu(q) q`. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Cuts Sarkozy.Recentering
open Sarkozy.Influence (OpBound chiR)

namespace Masks

abbrev Mask := Finset (Fin 3 × Fin 3)

private def table : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

private noncomputable def perm (i : Fin 6) := Equiv.ofBijective (table i)
  ((by decide +kernel : ∀ k, Function.Bijective (table k)) i)

private theorem witness : ∀ M ∈ Layer.masks51, ∃ r c : Fin 6,
    (table r 0,table c 0) ∈ M ∧ (table r 1,table c 1) ∈ M ∧ (table r 1,table c 0) ∉ M := by
  decide +kernel

private noncomputable def cube {F : Type*} (r : Fin 6) : Config F ≃ F × (F × F) where
  toFun x := (x (perm r 2),x (perm r 0),x (perm r 1))
  invFun a i := ![a.2.1,a.2.2,a.1] ((perm r).symm i)
  left_inv x := by
    funext k
    obtain ⟨i,rfl⟩ := (perm r).surjective k
    dsimp only
    rw [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv a := by simp

/-- Sum the counting-norm estimates of the slices in either frozen coordinate. -/
theorem slice_bound {P X Y : Type*} [Fintype P] [Fintype X] [Fintype Y]
    (K : P × X → P × Y → ℝ) (C : ℝ)
    (h : ∀ s t : P, OpBound univ univ (fun x y => K (s,x) (t,y)) C) :
    OpBound univ univ K (Fintype.card P * C) := by
  intro f
  let J (s t : P) (x : X) := ∑ y,K (s,x) (t,y) * f (t,y)
  have row (s : P) : ∑ x, (∑ t,J s t x)^2 ≤
      Fintype.card P * (C^2 * ∑ t : P, ∑ y : Y, f (t,y)^2) := by
    calc
      _ ≤ ∑ x, (Fintype.card P : ℝ) * ∑ t,J s t x ^ 2 := by
        apply sum_le_sum; intro x _
        simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun t => J s t x)
      _ = Fintype.card P * ∑ t : P,∑ x,J s t x ^ 2 := by rw [←mul_sum,sum_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [mul_sum]
        exact sum_le_sum fun t _ => h s t (fun y => f (t,y))
  simp only [Fintype.sum_prod_type]
  change (∑ s : P,∑ x, (∑ t,J s t x)^2) ≤ _
  apply (sum_le_sum fun s _ => row s).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul]; ring

variable {p : ℕ} [Fact p.Prime]

def sign (i j : Fin 3) : ZMod p := if i=j+2 then 1 else -1

private theorem sign_cases (i j : Fin 3) : sign (p:=p) i j=1 ∨ sign (p:=p) i j= -1 := by
  unfold sign; split <;> simp

/-- One entry of the physical signed character product, including absent edges. -/
noncomputable def cell (M : Mask) (i j : Fin 3) (x y : ZMod p) : ℝ :=
  if (i,j) ∈ M then chiR (sign i j * (y-x)) else 1

/-- A mask evaluated on the three coordinates of each of the two actual triangles. -/
noncomputable def monomial (M : Mask) (x y : Config (ZMod p)) : ℝ :=
  ∏ i, ∏ j, cell M i j (x i) (y j)

private theorem cell_le (M : Mask) (i j : Fin 3) (x y : ZMod p) : |cell M i j x y|≤1 := by
  unfold cell; split
  · exact Extraction.chiR_sign_mul_abs_le _ _
  · simp

private theorem abs_pair {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) : |x*y|≤1 := by
  rw [abs_mul]; simpa only [one_mul] using mul_le_mul hx hy (abs_nonneg _) zero_le_one

/-- Two disjoint character transforms survive freezing one input and one
output coordinate. The six-cycle guarantees an ordering with a missing
backwards connector, so the optional third edge costs only a multiplier. -/
theorem cube_bound (hp2 : p ≠ 2) {M : Mask} (hM : M ∈ Layer.masks51) :
    OpBound univ univ (monomial (p:=p) M) ((p:ℝ)^2) := by
  obtain ⟨r,c,h0,h1,h10⟩ := witness M hM
  let a := perm r
  let b := perm c
  change (a 0,b 0) ∈ M at h0
  change (a 1,b 1) ∈ M at h1
  change (a 1,b 0) ∉ M at h10
  let E := cell (p:=p) M
  let K (x y : ZMod p × (ZMod p × ZMod p)) :=
    monomial M ((cube r).symm x) ((cube c).symm y)
  have slices (s t : ZMod p) : OpBound univ univ (fun x y => K (s,x) (t,y)) p := by
    let Fout (u v : ZMod p) := E (a 0) (b 2) u t * E (a 1) (b 2) v t * E (a 2) (b 2) s t
    let Finp (u v : ZMod p) := E (a 2) (b 0) s u * E (a 2) (b 1) s v
    let Fmid := E (a 0) (b 1)
    have h := Extraction.insertedMultipliers_opBound hp2 (sign_cases (a 0) (b 0))
      (sign_cases (a 1) (b 1)) Fout Fmid Finp
      (fun u v => abs_pair (abs_pair (cell_le _ _ _ _ _) (cell_le _ _ _ _ _)) (cell_le _ _ _ _ _))
      (fun _ _ => cell_le _ _ _ _ _) (fun u v => abs_pair (cell_le _ _ _ _ _) (cell_le _ _ _ _ _))
    refine Extraction.OpBound.congr' h (fun x y => ?_) (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring)
    unfold K monomial
    rw [←a.prod_comp]
    simp_rw [← b.prod_comp (fun j => cell M _ j _ _)]
    simp only [Fin.prod_univ_three]
    have cr (k : Fin 3) : (cube r).symm (s,x) (a k) = ![x.1,x.2,s] k := by
      change ![x.1,x.2,s] (a.symm (a k)) = _; rw [a.symm_apply_apply]
    have cc (k : Fin 3) : (cube c).symm (t,y) (b k) = ![y.1,y.2,t] k := by
      change ![y.1,y.2,t] (b.symm (b k)) = _; rw [b.symm_apply_apply]
    simp only [cr,cc]
    change _ = E (a 0) (b 0) x.1 y.1 * E (a 0) (b 1) x.1 y.2 * E (a 0) (b 2) x.1 t *
      (E (a 1) (b 0) x.2 y.1 * E (a 1) (b 1) x.2 y.2 * E (a 1) (b 2) x.2 t) *
      (E (a 2) (b 0) s y.1 * E (a 2) (b 1) s y.2 * E (a 2) (b 2) s t)
    simp only [Fout,Fmid,Finp,E,cell,h0,h1,h10,↓reduceIte]
    ring
  have H := slice_bound K (p:ℝ) slices
  rw [ZMod.card,←sq] at H
  let e := cube (F:=ZMod p) r
  let e' := cube (F:=ZMod p) c
  have h := ExtractionK.opBound_transport H e e.symm (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun x _ => e.symm_apply_apply x) (fun x _ => e.apply_symm_apply x) e' e'.symm
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun y _ => e'.symm_apply_apply y)
    (fun y _ => e'.apply_symm_apply y)
  exact Extraction.OpBound.congr' h (fun x y => by simp [K,e,e']) rfl


/-- Restrict counting norm to the uniform distribution on the physical triangle
support; its exact density relative to the three-coordinate cube is `dMu(q)`. -/
theorem mask_form (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    {M : Mask} (hM : M ∈ Layer.masks51) (f g : Config (ZMod p) → ℝ) :
    let μ := graphLaw triangle hn
    |kernelForm μ μ (monomial M) f g| ≤
      Layer.dMu (1/(p:ℝ))*(1/(p:ℝ))*nrm μ f*nrm μ g := by
  let μ := graphLaw triangle hn
  let T : ℝ := (injLabellings (ZMod p) triangle).card
  have hT : 0<T := Nat.cast_pos.mpr (card_pos.mpr hn)
  let W (f : Config (ZMod p) → ℝ) (x : Config (ZMod p)) := μ.weight x*f x
  have wn (v : Config (ZMod p) → ℝ) : Real.sqrt (∑ x,(W v x)^2) = Real.sqrt (1/T)*nrm μ v := by
    unfold nrm ip FiniteLaw.expect
    rw [←Real.sqrt_mul (by positivity),mul_sum]
    congr 1
    apply sum_congr rfl; intro x _
    change ((if x ∈ injLabellings (ZMod p) triangle then 1/T else 0)*v x)^2 =
      1/T*((if x ∈ injLabellings (ZMod p) triangle then 1/T else 0)*(v x*v x))
    split <;> ring
  have form : kernelForm μ μ (monomial M) f g =
      ∑ x,∑ y,W f x*monomial M x y*W g y := by
    rw [kernelForm_apply]
    simp only [FiniteLaw.expect,mul_sum,W]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h := Spectral.bilinear_of_opBound _ (sq_nonneg (p:ℝ)) (cube_bound (by omega) hM) (W f) (W g)
  rw [wn f,wn g] at h
  change |kernelForm μ μ _ f g| ≤ _
  rw [form]
  apply h.trans_eq
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc := triangle_card h3
  change 8*T=(p:ℝ)*(p-1)*(p+1) at hc
  have heq : (p:ℝ)^2*(1/T) = Layer.dMu (1/(p:ℝ))*(1/(p:ℝ)) := by
    unfold Layer.dMu
    have d : 0<1-(1/(p:ℝ))^2 := by
      have a : 0≤1/(p:ℝ) := by positivity
      have b : 1/(p:ℝ)<1 := (div_lt_one hp).2 (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      nlinarith only [mul_pos (sub_pos.mpr b) (by linarith only [a] : 0<1+1/(p:ℝ))]
    have hdiff : (p:ℝ)^2-1≠0 := by
      have h := (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1:ℝ)<p)
      nlinarith only [mul_pos (sub_pos.mpr h) (by linarith only [hp] : 0<(p:ℝ)+1)]
    field_simp [hT.ne',hp.ne',d.ne',hdiff]
    nlinarith only [hc,congrArg (fun v : ℝ => v*(p:ℝ)^2) hc]
  calc
    _ = ((p:ℝ)^2*(Real.sqrt (1/T))^2)*nrm μ f*nrm μ g := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity),heq]

/-- The whole nonstar part of the actual triangle component. -/
noncomputable def nonstar (x y : Config (ZMod p)) : ℝ :=
  ∑ M ∈ Layer.masks51, monomial M x y

theorem nonstar_form (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (f g : Config (ZMod p) → ℝ) :
    let μ := graphLaw triangle hn
    |kernelForm μ μ nonstar f g| ≤
      51*Layer.dMu (1/(p:ℝ))*(1/(p:ℝ))*nrm μ f*nrm μ g := by
  let μ := graphLaw triangle hn
  have addForm (S : Finset Mask) : kernelForm μ μ (fun x y => ∑ M ∈ S, monomial M x y) f g =
      ∑ M ∈ S, kernelForm μ μ (monomial M) f g := by
    induction S using Finset.induction_on with
    | empty => simp [kernelForm,LinearMap.mk₂_apply]
    | @insert a S ha ih =>
      simp only [sum_insert ha]
      rw [←ih]
      simp only [kernelForm,LinearMap.mk₂_apply,mul_add,add_mul,sum_add_distrib]
  change |kernelForm μ μ (fun x y => ∑ M ∈ Layer.masks51, monomial M x y) f g| ≤ _
  rw [addForm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun M hM => mask_form h3 hn hM f g)).trans_eq
  simp only [sum_const,Layer.mask_table.2.2.2.2.1,nsmul_eq_mul,Nat.cast_ofNat]; ring

end Masks
end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
