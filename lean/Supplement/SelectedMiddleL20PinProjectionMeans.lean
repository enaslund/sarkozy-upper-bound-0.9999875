module

public import Supplement.SelectedMiddleL20ConstantPinNorm
public import Sarkozy.PositiveRoots.CoherentPairMeans

/-! Translation-invariant weighted core marginals, and the two physical pin feature means. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features

open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

theorem incident_expand (j : Fin 4) (t : ZMod p) (b : PairT (ZMod p)) :
    CorePin.incident j t b=1+sgn j*(chi (b.val.1-t)+chi (b.val.2-t))+chi (b.val.1-t)*chi (b.val.2-t) := by
  have es : sgn j*sgn j=1 := by fin_cases j <;> norm_num [sgn]
  unfold CorePin.incident
  linear_combination chi (b.val.1-t)*chi (b.val.2-t)*es

theorem incident_mean [Nonempty (PairT (ZMod p))] (h3 : p%4=3) (j : Fin 4) (t : ZMod p) :
    pairLaw.expect (CorePin.incident j t)=1-(p:ℝ)⁻¹ := by
  rw [pairLaw.expect_congr (incident_expand j t)]
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,
    pair_fst_expect (fun a => chi (a-t)),pair_snd_expect (fun a => chi (a-t)),CorePin.Stars.chi_mean h3,
    pair_chi_product_expect (by omega : p≠2) t]
  ring

variable [Nonempty (CoreT (ZMod p))]

private theorem column_mean (K : CoreT (ZMod p)→ZMod p→ℝ)
    (ht : ∀ a C z,K (affCoreEquiv (map_one _) a C) (z+a)=K C z) (t : ZMod p) :
    coreLaw.expect (fun C => K C t)=coreLaw.expect (fun C => (fieldLaw p).expect (K C)) := by
  calc
    _ = (fieldLaw p).expect (fun z => coreLaw.expect (fun C => K C z)) := by
      simp only [coreKernel_column_mean_const K ht,FiniteLaw.expect_const]
    _ = _ := Cuts.expect_comm _ _ _

theorem weighted_coordinate (i : Fin 4) (a : CoreT (ZMod p)→ℝ)
    (ha : ∀ t C,a (affCoreEquiv (map_one _) t C)=a C) (h : ZMod p→ℝ) :
    coreLaw.expect (fun C => a C*h (C.val i))=coreLaw.expect a*(fieldLaw p).expect h := by
  let K := feature (fun C : CoreT (ZMod p) => C.val i) a
  have ht (t : ZMod p) (C : CoreT (ZMod p)) (z : ZMod p) :
      K (affCoreEquiv (map_one _) t C) (z+t)=K C z := by
    change (if 1*C.val i+t=z+t then (p:ℝ)*a (affCoreEquiv (map_one _) t C) else 0)=_
    simp only [one_mul,add_left_inj,ha,K,feature]
  have hrow (C : CoreT (ZMod p)) : (fieldLaw p).expect (K C)=a C := by
    simpa only [K,recOp,mul_one] using action (fun D : CoreT (ZMod p) => D.val i) a (fun _ => 1) C
  have hcol (z : ZMod p) : coreLaw.expect (fun C => K C z)=coreLaw.expect a := by
    rw [column_mean K ht z]; simp only [hrow]
  calc
    _ = coreLaw.expect (recOp (fieldLaw p) K h) :=
      coreLaw.expect_congr fun C => (action _ _ _ C).symm
    _ = (fieldLaw p).expect (fun z => coreLaw.expect (fun C => K C z*h z)) := Cuts.expect_comm _ _ _
    _ = _ := by simp only [FiniteLaw.expect_mul_const,hcol,FiniteLaw.expect_const_mul]

theorem weighted_kernel (a : CoreT (ZMod p)→ℝ)
    (ha : ∀ t C,a (affCoreEquiv (map_one _) t C)=a C) (z : ZMod p) :
    coreLaw.expect (fun C => a C*Kz z C.val)=coreLaw.expect (fun C => a C*Kbar C.val) := by
  let K := fun (C : CoreT (ZMod p)) (s : ZMod p) => a C*Kz s C.val
  have ht (t : ZMod p) (C : CoreT (ZMod p)) (s : ZMod p) :
      K (affCoreEquiv (map_one _) t C) (s+t)=K C s := by
    dsimp only [K]; rw [ha]
    congr 1
    change Kz (s+t) (affCore 1 t C.val)=Kz s C.val
    simpa only [one_mul] using Kz_affine (map_one (quadraticChar (ZMod p))) t s C.val
  rw [column_mean K ht z]
  apply FiniteLaw.expect_congr; intro C
  simp only [K,FiniteLaw.expect_const_mul]
  rw [fieldLaw,FiniteLaw.expect_uniform]; rfl

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
