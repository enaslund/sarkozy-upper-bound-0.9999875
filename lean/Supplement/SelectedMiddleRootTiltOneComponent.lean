module

public import Supplement.SelectedMiddleRootTiltPassiveCharacter

/-! The entire one-component term, including the linear score and its square,
from the unweighted norm of the actual six-cycle triangle kernel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap

variable {p : ℕ} [Fact p.Prime]
abbrev T (p : ℕ) := Config (ZMod p)
abbrev TT (p : ℕ) := T p × T p

noncomputable def productScore (i j : Fin 3) (x y : TT p) :=
  pairScore (x.1 i,x.2 j) (y.1 i,y.2 j)

/-- The exact factors appearing before normalization in the score and its
square, with the same auxiliary label in both copies. -/
private theorem gram (i j : Fin 3) (K : T p → T p → ℝ) (x y : TT p) :
    K x.1 y.1 * productScore i j x y =
      Real.sqrt (p:ℝ) * inserted (FiniteLaw.uniform (ZMod p)) (single i) (single j) K x y ∧
    K x.1 y.1 * (productScore i j x y)^2 =
      (p:ℝ) * inserted (FiniteLaw.uniform (ZMod p×ZMod p)) (double i) (double j) K x y := by
  let h (s : ZMod p) := (single i x.1 s*single j x.2 s)*(single i y.1 s*single j y.2 s)
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs := Real.sqrt_pos.mpr hp
  have e : productScore i j x y = (∑ s,h s)/Real.sqrt (p:ℝ) := by
    unfold productScore pairScore; rw [ZMod.card]; rfl
  rw [e]; unfold inserted
  simp only [FiniteLaw.expect_uniform,Fintype.sum_prod_type,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  constructor
  · change K x.1 y.1*((∑ s,h s)/Real.sqrt (p:ℝ))=Real.sqrt (p:ℝ)*(K x.1 y.1*((∑ s,h s)/(p:ℝ)))
    field_simp; rw [Real.sq_sqrt hp.le]
  · have terms (s t : ZMod p) : (double i x.1 (s,t)*double j x.2 (s,t))*
        (double i y.1 (s,t)*double j y.2 (s,t))=h s*h t := by dsimp only [double,h]; ring
    simp only [terms,←sum_mul_sum,sq]
    field_simp; rw [Real.sq_sqrt hp.le]

/-- Multiplication by the full individual-square score of a passive triangle
costs at most `1+2ur+u²`. -/
theorem weighted (hp2 : p≠2) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (i j : Fin 3) (u : ℝ) (hu : 0≤u) (K : T p → T p → ℝ) {C : ℝ} (hC : 0≤C)
    (hK : ∀ f g, let μ := graphLaw triangle hn; |kernelForm μ μ K f g|≤C*nrm μ f*nrm μ g)
    (f g : TT p → ℝ) :
    let μ := graphLaw triangle hn
    let ν := μ.product μ
    |kernelForm ν ν (fun x y => K x.1 y.1*(1+u*productScore i j x y)^2) f g|≤
      C*(1+2*u*(1/Real.sqrt (p:ℝ))+u^2)*nrm ν f*nrm ν g := by
  let μ := graphLaw triangle hn
  let ν := μ.product μ
  let e := FiniteLaw.uniform Unit
  let A := inserted e (fun (_ : T p) (_ : Unit) => 1) (fun (_ : T p) (_ : Unit) => 1) K
  let B := inserted (FiniteLaw.uniform (ZMod p)) (single i) (single j) K
  let D := inserted (FiniteLaw.uniform (ZMod p×ZMod p)) (double i) (double j) K
  let r := 1/Real.sqrt (p:ℝ)
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs := Real.sqrt_pos.mpr hp
  have hq : r^2=1/(p:ℝ) := by dsimp only [r]; rw [div_pow,Real.sq_sqrt hp.le,one_pow]
  have habs (k : Fin 3) (x : T p) (s : ZMod p) : |single k x s|≤1 := abs_chi_le_one _
  have hdb (k : Fin 3) (x : T p) (s : ZMod p×ZMod p) : |double k x s|≤1 := by
    unfold double; rw [abs_mul]
    exact (mul_le_mul (habs k x s.1) (habs k x s.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have ha : |kernelForm ν ν A f g|≤C*nrm ν f*nrm ν g := by
    have hj (v : T p → ℝ) : nrm e (recAdj μ (fun (_ : T p) (_ : Unit) => (1:ℝ)) v)≤1*nrm μ v := by
      unfold recAdj; simp only [one_mul]
      have hh : nrm e (fun _ => μ.expect v)=|μ.expect v| := by
        unfold nrm ip; rw [FiniteLaw.expect_const,←sq,Real.sqrt_sq_eq_abs]
      rw [hh]; exact abs_expect_le_nrm μ v
    simpa only [one_pow,mul_one,A,ν] using form μ μ e _ _ K zero_le_one hC (fun _ _ => by norm_num) hj hK f g
  have hb := form μ μ (FiniteLaw.uniform (ZMod p)) (single i) (single j) K (by positivity : 0≤r)
    hC (habs i) (single_adj hp2 hn j) hK f g
  have hd := form μ μ (FiniteLaw.uniform (ZMod p×ZMod p)) (double i) (double j) K (by positivity : 0≤r)
    hC (hdb i) (double_adj hp2 hn j) hK f g
  have kernel : (fun x y : TT p => K x.1 y.1*(1+u*productScore i j x y)^2)=
      fun x y => 1*A x y+(2*u*Real.sqrt (p:ℝ))*B x y+(u^2*(p:ℝ))*D x y := by
    funext x y
    have a : A x y=K x.1 y.1 := by simp [A,inserted]
    have ⟨b,d⟩ := gram i j K x y
    calc
      _ = K x.1 y.1 + (2*u)*(K x.1 y.1*productScore i j x y)+u^2*(K x.1 y.1*(productScore i j x y)^2) := by ring
      _ = _ := by rw [a,b,d]; dsimp only [B,D]; ring
  dsimp only
  rw [kernel,kernelForm_lin3,one_mul]
  apply (abs_add_le _ _).trans
  have lb : |(2*u*Real.sqrt (p:ℝ))*kernelForm ν ν B f g| ≤
      (2*u*Real.sqrt (p:ℝ))*(C*r^2*nrm ν f*nrm ν g) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*u*Real.sqrt (p:ℝ))]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have ld : |(u^2*(p:ℝ))*kernelForm ν ν D f g| ≤ (u^2*(p:ℝ))*(C*r^2*nrm ν f*nrm ν g) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤u^2*(p:ℝ))]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add ha lb)) ld).trans_eq
  change C*nrm ν f*nrm ν g+2*u*Real.sqrt (p:ℝ)*(C*r^2*nrm ν f*nrm ν g)+
    u^2*(p:ℝ)*(C*r^2*nrm ν f*nrm ν g)=C*(1+2*u*r+u^2)*nrm ν f*nrm ν g
  rw [hq]; dsimp only [r]; field_simp
  linear_combination 2*C*nrm ν f*nrm ν g*u*(Real.sq_sqrt hp.le)

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
