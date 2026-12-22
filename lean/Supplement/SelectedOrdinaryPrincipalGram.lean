module

public import Supplement.SelectedOrdinaryPrincipalMonomials

/-! The uniform second moment of each signed old-pin polynomial. The diagonal
uses its exact square mass and only the off-diagonal terms pay a Weil error. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem gram_sum {X K : Type*} [Fintype X] [DecidableEq K] (μ : FiniteLaw X) (D : Finset K)
    (a : K→ℝ) (f : K→X→ℝ) {e : ℝ} (ep : 0≤e)
    (diag : ∀i∈D,ip μ (f i) (f i)≤1)
    (off : ∀i∈D,∀j∈D,i≠j → |ip μ (f i) (f j)|≤e) :
    nrm μ (fun x=>∑i∈D,a i*f i x)^2≤(∑i∈D,a i^2)+e*(∑i∈D,|a i|)^2 := by
  have scalar (i j : K) : ip μ (fun x=>a i*f i x) (fun x=>a j*f j x)=(a i*a j)*ip μ (f i) (f j) := by
    unfold ip;rw [←FiniteLaw.expect_const_mul];exact μ.expect_congr fun x=>by ring
  have term (i : K) (hi : i∈D) (j : K) (hj : j∈D) :
      (a i*a j)*ip μ (f i) (f j)≤(if i=j then a i^2 else 0)+e*(|a i| * |a j|) := by
    split_ifs with eq
    · subst j;rw [←sq];have hd:=mul_le_mul_of_nonneg_left (diag i hi) (sq_nonneg (a i))
      have hz:=mul_nonneg ep (mul_nonneg (abs_nonneg (a i)) (abs_nonneg (a i)))
      linarith only [hd,hz]
    · rw [zero_add,mul_comm e]
      exact (le_abs_self _).trans <| by
        rw [abs_mul,abs_mul];exact mul_le_mul_of_nonneg_left (off i hi j hj eq) (by positivity)
  rw [←ip_self_eq,ip_sum_sum]
  simp only [scalar]
  apply (sum_le_sum (s:=D) (fun i hi=>sum_le_sum (s:=D) (fun j hj=>term i hi j hj))).trans
  simp only [sum_add_distrib,←mul_sum,←sum_mul,sum_ite_eq]
  simp only [sum_ite_mem,inter_self,sq]
  exact le_rfl

theorem ideal_norm (hp : 10^14≤p) (hW : Target.Weil) {b : Flat p} (hb : Function.Injective b)
    (T : Finset I) :
    nrm (FiniteLaw.uniform (ZMod p)) (ideal b T)^2≤(squareMass T:ℝ)+9*(√(p:ℝ))⁻¹*(pinMass T:ℝ)^2 := by
  let uni := FiniteLaw.uniform (ZMod p)
  have diag (U : Finset I) : ip uni (mon b U) (mon b U)≤1 := by
    unfold ip
    apply (uni.expect_mono (g:=fun _=>1) _).trans_eq (uni.expect_const 1)
    intro z
    have h:=abs_le.mp (abs_mon b U z)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (show 0≤1+mon b U z by linarith only [h.1])]
  have q := gram_sum uni (activePins T) (fun U=>(weight T U:ℝ)) (mon b) (e:=9*(√(p:ℝ))⁻¹)
    (by positivity) (fun U _=>diag U) (fun _ hu _ hv ne=>inner_monomials hW hp hb (card_pins hu).1 (card_pins hv).1 ne)
  unfold ideal
  simpa only [uni,squareMass,pinMass,Int.cast_sum,Int.cast_pow,Int.cast_abs] using q

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
