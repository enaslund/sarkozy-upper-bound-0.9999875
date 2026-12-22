module

public import Supplement.SelectedMiddleL20TiltCubicPhysical

/-! Square-affine invariance makes an unordered core pair uniform even after weighting
the core by any invariant function. This permits an L² fluctuation estimate for the
rectangle mass in a pair projection, without a supremum bound on that mass. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform

open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots

variable {p : ℕ} [Fact p.Prime]

private def pin (a : ZMod p×ZMod p) (v w : ZMod p) : ℝ :=
  (if a=(v,w) then 1 else 0)+(if a=(w,v) then 1 else 0)

private theorem pin_sum (F : PairT (ZMod p)→ℝ) (hs : ∀ b, F (swapPair b)=F b)
    (a : PairT (ZMod p)) :
    (∑ b : PairT (ZMod p), pin a.val b.val.1 b.val.2*F b)=2*F a := by
  classical
  have sw (b : PairT (ZMod p)) : a.val=(b.val.2,b.val.1) ↔ swapPair a=b := by
    change a.val=b.val.swap ↔ swapPair a=b
    constructor
    · intro e; apply Subtype.ext; exact congrArg Prod.swap e
    · intro e; exact congrArg (fun x : PairT (ZMod p) => x.val.swap) e
  have e (b : PairT (ZMod p)) : (a.val=(b.val.1,b.val.2)) ↔ a=b := Subtype.ext_iff.symm
  simp only [pin,e,sw,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
    ↓reduceIte,hs]
  ring

private theorem pin_aff {α : ZMod p} (ha : α≠0) (β : ZMod p) (a : ZMod p×ZMod p) (v w : ZMod p) :
    pin (affPair α β a) (α*v+β) (α*w+β)=pin a v w := by
  have inj : Function.Injective (fun x : ZMod p => α*x+β) :=
    fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h)
  have e (x y) : affPair α β a=(α*x+β,α*y+β) ↔ a=(x,y) := by
    simp only [Prod.ext_iff,affPair,inj.eq_iff]
  simp only [pin,e]

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem weighted_core_pair (h3 : p%4=3) (side : Bool) (m : CoreT (ZMod p)→ℝ)
    (hm : ∀ (α β : ZMod p) (ha : quadraticChar (ZMod p) α=1) (c : CoreT (ZMod p)),
      m (affCoreEquiv ha β c)=m c)
    (F : PairT (ZMod p)→ℝ) (hs : ∀ a, F (swapPair a)=F a) :
    coreLaw.expect (fun c => m c*F (CoreFibre.corePair side c))=coreLaw.expect m*pairLaw.expect F := by
  classical
  let pr := CoreFibre.corePair (p:=p) side
  let row (v w : ZMod p) := coreLaw.expect (fun c => m c*pin (pr c).val v w)
  have const (b c : PairT (ZMod p)) : row b.val.1 b.val.2 = row c.val.1 c.val.2 := by
    apply pair_const (JointRows.PaleyGauss.chi_neg_one h3) (m:=row) _ _ b.property c.property
    · intro α β ha v w
      unfold row coreLaw
      simp only [FiniteLaw.expect_uniform]
      congr 1
      rw [←(affCoreEquiv ha β).sum_comp]
      apply sum_congr rfl; intro c _
      have a : (pr (affCoreEquiv ha β c)).val=affPair α β (pr c).val := by
        cases side
        · exact congrArg Subtype.val (aPr_affine ha β c)
        · exact congrArg Subtype.val (cPr_affine ha β c)
      rw [hm α β ha c,a,pin_aff (ne_zero_of_chi ha)]
    · intro v w
      unfold row
      apply coreLaw.expect_congr; intro c
      simp only [pin,add_comm]
  let b₀ := Classical.arbitrary (PairT (ZMod p))
  let d := row b₀.val.1 b₀.val.2
  have sum_formula (G : PairT (ZMod p)→ℝ) (symm : ∀ b, G (swapPair b)=G b) :
      d*(∑ b,G b)=2*coreLaw.expect (fun c => m c*G (pr c)) := by
    calc
      _ = ∑ b : PairT (ZMod p), row b.val.1 b.val.2*G b := by
        rw [mul_sum]; exact sum_congr rfl (fun b _ => by rw [const b b₀])
      _ = coreLaw.expect (fun c => ∑ b : PairT (ZMod p), m c*(pin (pr c).val b.val.1 b.val.2*G b)) := by
        simp only [Sarkozy.JointRows.StarOps.expect_finset_sum,←mul_assoc,FiniteLaw.expect_mul_const,row]
      _ = _ := by simp_rw [←mul_sum,pin_sum G symm,show ∀ a b:ℝ,a*(2*b)=2*(a*b) from fun a b=>by ring,
        FiniteLaw.expect_const_mul]
  have d1 := sum_formula (fun _=>1) (fun _=>rfl)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at d1
  have dF := sum_formula F hs
  change coreLaw.expect (fun c => m c*F (pr c))=coreLaw.expect m*(FiniteLaw.uniform _).expect F
  rw [FiniteLaw.expect_uniform]
  have ne : (Fintype.card (PairT (ZMod p)):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  linarith only [congrArg (fun s:ℝ=>s*∑ b,F b) d1,congrArg (fun s:ℝ=>s*Fintype.card (PairT (ZMod p))) dF]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
