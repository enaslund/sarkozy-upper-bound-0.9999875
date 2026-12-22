module

public import Supplement.SelectedMiddleL20PinBlockAlgebra

/-! The three protected kernels of the twenty constant pins, on the independent physical half.
The full auxiliary label space is retained, so the constant contributions are included. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full)

variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))]

noncomputable def coreEval (C : CoreT (ZMod p)) : (Full p→ℝ)→ₗ[ℝ]ℝ where
  toFun f := corePart f C
  map_add' _ _ := FiniteLaw.expect_add _ _ _
  map_smul' _ _ := FiniteLaw.expect_const_mul _ _ _

variable [Nonempty (CoreT (ZMod p))]

private noncomputable def beforeCenter (b : PairT (ZMod p)) : (Full p→ℝ)→ₗ[ℝ]ℝ where
  toFun f := coreLaw.expect (fun C => rmass C*f (C,b))/aNorm p
  map_add' f g := by simp only [Pi.add_apply,mul_add,FiniteLaw.expect_add,add_div]
  map_smul' c f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,FiniteLaw.expect_const_mul,mul_div_assoc]

noncomputable def privateEval (b : PairT (ZMod p)) : (Full p→ℝ)→ₗ[ℝ]ℝ where
  toFun f := privatePart f b
  map_add' f g := by
    change beforeCenter b (f+g)-pairLaw.expect (fun t => beforeCenter t (f+g))=_
    simp only [map_add,FiniteLaw.expect_add]
    change _=(beforeCenter b f-pairLaw.expect (fun t => beforeCenter t f))+(beforeCenter b g-pairLaw.expect (fun t => beforeCenter t g))
    ring
  map_smul' c f := by
    change beforeCenter b (c • f)-pairLaw.expect (fun t => beforeCenter t (c • f))=_
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,FiniteLaw.expect_const_mul]
    change _=c*(beforeCenter b f-pairLaw.expect (fun t => beforeCenter t f))
    ring

omit [Nonempty (CoreT (ZMod p))] in
private theorem coreEval_apply (C : CoreT (ZMod p)) (f : Full p→ℝ) : coreEval C f=corePart f C := rfl

private theorem privateEval_apply (b : PairT (ZMod p)) (f : Full p→ℝ) : privateEval b f=privatePart f b := rfl

omit [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))] [Fact p.Prime] in
private theorem coreCoreSum (t : ℝ) (U V : Fin 4→ℝ) :
    (∑ e : Fin 4×Fin 4,t*U e.1*(t*V e.2))=t^2*(∑ i,U i)*(∑ i,V i) := by
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_four]; ring

private theorem pairPairSum (t r w r' w' : ℝ) :
    (∑ e : Fin 4×Fin 4,t*(sgn e.2*r+w)*(t*(sgn e.1*r'+w')))=16*t^2*w*w' := by
  rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_four,sgn]; ring

private theorem corePairSum (s t r w : ℝ) (U : Fin 4→ℝ) :
    (∑ e : Fin 4×Fin 4,s*U e.1*(t*(sgn e.1*r+w)))=
      4*s*t*((∑ i,sgn i*U i)*r+(∑ i,U i)*w) := by
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_four]; ring

private theorem twoSum (s : ℝ) (U V : Fin 2→ℝ) :
    (∑ e : Fin 2×Fin 2,s*U e.1*(s*V e.2))=s^2*(∑ l,U l)*(∑ l,V l) := by
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]; ring

noncomputable def corePoints (C : CoreT (ZMod p)) (z : ZMod p) := ∑ i,point (C.val i) z
noncomputable def signedPoints (C : CoreT (ZMod p)) (z : ZMod p) := ∑ i,sgn i*point (C.val i) z
noncomputable def pairPoints (b : PairT (ZMod p)) (z : ZMod p) := ∑ l,(point (Completions.ends b l) z-1)
noncomputable def chiSum (b : PairT (ZMod p)) (z : ZMod p) := chi (b.val.1-z)+chi (b.val.2-z)
noncomputable def chiPair (b : PairT (ZMod p)) (z : ZMod p) := chi (b.val.1-z)*chi (b.val.2-z)+(p:ℝ)⁻¹

private theorem pair_F (h3 : p%4=3) (i j : Fin 4) (b : PairT (ZMod p)) (z : ZMod p) :
    privatePart (fun x => F i j x z) b=k p*(sgn j*chiSum b z+chiPair b z) := by
  rw [private_F_kernel h3,incident_expand]; unfold chiSum chiPair; ring

omit [Nonempty (CoreT (ZMod p))] in
/-- The uncentered field Gram includes both constant-label terms in the core block. -/
theorem core_core_block (h3 : p%4=3) (C D : CoreT (ZMod p)) :
    corePart (fun x => corePart (B x) D) C=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z =>
      (1-(p:ℝ)⁻¹)^2*corePoints C z*corePoints D z+4*Kz z C.val*Kz z D.val) := by
  rw [←coreEval_apply,show (fun x => corePart (B x) D)=(fun x => coreEval D (B x)) from rfl,B_block]
  simp only [coreEval_apply,core_F_kernel h3,core_G_kernel,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,corePoints]
  congr 1; apply FiniteLaw.expect_congr; intro z
  rw [coreCoreSum _ (fun i => point (C.val i) z) (fun i => point (D.val i) z)]; ring

/-- The private-private compression. The character-sum terms cancel exactly across the 16 pins. -/
theorem private_private_block (h3 : p%4=3) (b d : PairT (ZMod p)) :
    privatePart (fun x => privatePart (B x) d) b=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z =>
      16*k p^2*chiPair b z*chiPair d z+kPrime p^2*pairPoints b z*pairPoints d z) := by
  rw [←privateEval_apply,show (fun x => privatePart (B x) d)=(fun x => privateEval d (B x)) from rfl,B_block]
  simp only [privateEval_apply,pair_F h3,private_G_kernel,pairPairSum,pairPoints]
  congr 1; apply FiniteLaw.expect_congr; intro z
  rw [twoSum _ (fun i => point (Completions.ends b i) z-1) (fun i => point (Completions.ends d i) z-1)]

/-- The rectangular core-private block with its prescribed signed singleton combination. -/
theorem core_private_block (h3 : p%4=3) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    corePart (fun x => privatePart (B x) b) C=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z =>
      4*(1-(p:ℝ)⁻¹)*k p*(signedPoints C z*chiSum b z+corePoints C z*chiPair b z)+
      2*kPrime p*Kz z C.val*pairPoints b z) := by
  rw [←coreEval_apply,show (fun x => privatePart (B x) b)=(fun x => privateEval b (B x)) from rfl,B_block]
  simp only [coreEval_apply,privateEval_apply,core_F_kernel h3,core_G_kernel,pair_F h3,private_G_kernel,
    signedPoints,corePoints,pairPoints]
  congr 1; apply FiniteLaw.expect_congr; intro z
  rw [corePairSum _ _ _ _ (fun i => point (C.val i) z),Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
