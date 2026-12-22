module

public import Supplement.PhysicalSelectedMiddleMatchingPrimeStar

/-! Centered symmetric and full coupling estimates of the actual one-prime
matching graph, with constants for the two-coordinate and higher sectors. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.NormBoundsPaper3 Sarkozy.MiddleComparison Sarkozy.NormBoundsPaper2 Sarkozy.SignedGram
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

noncomputable def symM {X : Type} (P : Matrix X X ℝ) : Matrix X X ℝ := (1/2:ℝ) • (P+Pᵀ)

private theorem form_sym (hE : (eSet (F:=ZMod p)).Nonempty) (h3 : p%4=3)
    (u v : Triple p→ℝ) :
    u ⬝ᵥ (symM (P3 hE)*ᵥ v)=(1/Nk (p:=p))*(1/4)*
      (∑a,∑b,red u a*red v b*1-∑a,∑b,red u a*red v b*z0 (b.1-a.2)-∑a,∑b,red u a*red v b*z0 (b.2-a.1)+
       ∑a,∑b,red u a*red v b*(z0 (b.1-a.2)*z0 (b.2-a.1))+∑a,∑b,red u a*red v b*(chC a b*chH a b)) := by
  let U := red u
  let V := red v
  have ht : u ⬝ᵥ ((P3 hE)ᵀ*ᵥ v)=v ⬝ᵥ ((P3 hE)*ᵥ u) := by
    rw [Matrix.mulVec_transpose,dotProduct_comm u,←Matrix.dotProduct_mulVec]
  have hrev : v ⬝ᵥ (P3 hE *ᵥ u)=(1/Nk (p:=p))*∑a,∑b,U a*g2 b a*V b := by
    rw [form_red,sum_comm]
    congr 1
    exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>by ring
  simp only [symM,Matrix.smul_mulVec,Matrix.add_mulVec,dotProduct_smul,dotProduct_add,smul_eq_mul,ht]
  rw [hrev,form_red]
  have e a b : U a*g2 a b*V b+U a*g2 b a*V b=(1/2)*(U a*V b*1-U a*V b*z0 (b.1-a.2)-U a*V b*z0 (b.2-a.1)+
     U a*V b*(z0 (b.1-a.2)*z0 (b.2-a.1))+U a*V b*(chC a b*chH a b)) := by
    have hs := g2_sym h3 a b
    calc _ = U a*V b*(g2 a b+g2 b a) := by ring
         _ = _ := by rw [hs];ring
  change _*((1/Nk (p:=p))*(∑a,∑b,U a*g2 a b*V b)+(1/Nk (p:=p))*(∑a,∑b,U a*g2 b a*V b))= _
  rw [←mul_add,←sum_add_distrib]
  simp_rw [←sum_add_distrib,e]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,U,V]
  ring

noncomputable def symRate (p : ℕ) : ℝ := (3*(p:ℝ)+1)/((p:ℝ)^2-3*p+4)

theorem prime_symmetric_form (hE : (eSet (F:=ZMod p)).Nonempty) (hp : 7≤p) (h3 : p%4=3)
    (u v : Triple p→ℝ) (hu : ∑x,m3 p x*u x=0) (hv : ∑x,m3 p x*v x=0) :
    |u ⬝ᵥ (symM (P3 hE) *ᵥ v)| ≤ symRate p*Real.sqrt (∑x,m3 p x*u x^2)*Real.sqrt (∑x,m3 p x*v x^2) := by
  have hp3 : 3≤p := by omega
  let U := red u
  let V := red v
  let S := Real.sqrt (n2 U)*Real.sqrt (n2 V)
  have hU := red_offDiag u
  have hV := red_offDiag v
  have hU0 := red_sum_zero hp3 hu
  have hV0 := red_sum_zero hp3 hv
  have h1 : ∑a,∑b,U a*V b*1=0 := by simp only [mul_one,←mul_sum,←sum_mul];rw [show (∑i,V i)=0 from hV0,mul_zero]
  have b4 := (bzC hU hV hU0 hV0).trans_eq (show (p:ℝ)*Real.sqrt (n2 U)*Real.sqrt (n2 V)=(p:ℝ)*S by ring)
  have b5 := (bzD hU hV hU0 hV0).trans_eq (show (p:ℝ)*Real.sqrt (n2 U)*Real.sqrt (n2 V)=(p:ℝ)*S by ring)
  have b6 := bzz U V
  have b7 := (bCC h3 U V).trans_eq (show (p:ℝ)*Real.sqrt (n2 U)*Real.sqrt (n2 V)=(p:ℝ)*S by ring)
  have hN := (Nk_pos hE).le
  have hA : 0≤(1/Nk (p:=p))*(1/4) := by positivity
  have hp7 : (7:ℝ)≤p := by exact_mod_cast hp
  have hs := sqrt_scale (K:=3*(p:ℝ)+1) (c:=((p:ℝ)-2)*volume p) (by positivity)
    (mul_nonneg (by linarith) (M3_pos hp3).le)
    (red_sq_m3 hp3 u) (red_sq_m3 hp3 v)
  rw [form_sym hE h3,abs_mul,abs_of_nonneg hA]
  change _*|∑a,∑b,U a*V b*1-∑a,∑b,U a*V b*z0 (b.1-a.2)-∑a,∑b,U a*V b*z0 (b.2-a.1)+
    ∑a,∑b,U a*V b*(z0 (b.1-a.2)*z0 (b.2-a.1))+∑a,∑b,U a*V b*(chC a b*chH a b)|≤_
  rw [h1]
  calc _ ≤ ((1/Nk (p:=p))*(1/4))*((3*(p:ℝ)+1)*S) := by
         apply mul_le_mul_of_nonneg_left _ hA
         rw [abs_le] at b4 b5 b6 b7 ⊢
         change -S≤_ ∧ _≤S at b6
         constructor <;> linarith only [b4.1,b4.2,b5.1,b5.2,b6.1,b6.2,b7.1,b7.2]
       _ ≤ ((1/Nk (p:=p))*(1/4))*((3*(p:ℝ)+1)*(((p:ℝ)-2)*volume p)*Real.sqrt (∑x,m3 p x*u x^2)*Real.sqrt (∑x,m3 p x*v x^2)) := by
         apply mul_le_mul_of_nonneg_left _ hA
         simpa only [mul_assoc,S,U,V] using hs
       _ = _ := by
         have he := norm_const hE hp h3 (3*(p:ℝ)+1)
         change _=symRate p at he
         rw [←he]
         dsimp [volume]
         ring

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
