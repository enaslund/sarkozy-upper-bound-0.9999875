module

public import Supplement.SelectedMiddleRootTiltPinnedProduct

/-! On each pair of pinned triangle slices, a selected nonempty mask has a
single exposed character transform and bounded output and input multipliers. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Pinned
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Influence
open Passive Masks
variable {p : ℕ} [Fact p.Prime]

private theorem abs_product {a b C : ℝ} (ha : |a|≤1) (hb : |b|≤C) : |a*b|≤C := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul C)

/-- Every remaining edge either has its input pinned or has its output
pinned; only the chosen character involves both free variables. -/
theorem factor_mask {M : Mask} {e : Fin 3×Fin 3} (he : e∈M) (s t : Arc p) :
    ∃ O I : ZMod p → ℝ, (∀ a,|O a|≤1) ∧ (∀ b,|I b|≤1) ∧ ∀ a b,
      monomial M (unpack e.1 s a) (unpack e.2 t b) =
        chiR (sign e.1 e.2*(b-a))*O a*I b := by
  let L (v : Fin 3×Fin 3) (a : ZMod p) := if v.2=e.2 then 1 else term (unpack e.1 s a) (unpack e.2 t 0) v
  let R (v : Fin 3×Fin 3) (b : ZMod p) := if v.2=e.2 then term (unpack e.1 s 0) (unpack e.2 t b) v else 1
  refine ⟨fun a => ∏ v∈M.erase e,L v a,fun b => ∏ v∈M.erase e,R v b,?_,?_,?_⟩
  · intro a; rw [abs_prod];apply prod_le_one₀ (fun _ _=>abs_nonneg _)
    intro v _; unfold L; split
    · simp
    · exact Extraction.chiR_sign_mul_abs_le _ _
  · intro b; rw [abs_prod];apply prod_le_one₀ (fun _ _=>abs_nonneg _)
    intro v _; unfold R; split
    · exact Extraction.chiR_sign_mul_abs_le _ _
    · simp
  · intro a b
    rw [monomial_eq,←mul_prod_erase M _ he]
    have main : term (unpack e.1 s a) (unpack e.2 t b) e=chiR (sign e.1 e.2*(b-a)) := by
      unfold term;rw [unpack_self,unpack_self]
    rw [main,mul_assoc,←prod_mul_distrib]
    congr 1
    apply prod_congr rfl;intro v hv
    have hne := (mem_erase.mp hv).1
    by_cases hc : v.2=e.2
    · have hr : v.1≠e.1 := fun hr => hne (Prod.ext hr hc)
      simp only [L,R,hc,↓reduceIte,one_mul,term]
      rw [unpack_other e.1 v.1 hr s a 0]
    · simp only [L,R,hc,↓reduceIte,mul_one,term]
      rw [unpack_other e.2 v.2 hc t b 0]

private def side {F : Type*} (flag : Bool) (x y : F) := if flag then x else y

private theorem matching (hp2 : p≠2) (a b : Bool) {σ τ : ZMod p} (hs : σ=1∨σ= -1) (ht : τ=1∨τ= -1)
    (O I G : ZMod p → ZMod p → ℝ) {C : ℝ}
    (hO : ∀ x y, |O x y|≤1) (hI : ∀ x y, |I x y|≤1) (hG : ∀ x y, |G x y|≤C) :
    OpBound univ univ (fun x y : ZMod p×ZMod p => chiR (σ*(y.1-x.1))*chiR (τ*(y.2-x.2))*
      O x.1 x.2*I y.1 y.2*G (side a x.1 y.1) (side b x.2 y.2)) ((p:ℝ)*C) := by
  have h₁ (_ _ : ZMod p) : |(1:ℝ)|≤1 := by norm_num
  cases a <;> cases b
  · have h := Extraction.insertedMultipliers_opBound hp2 hs ht O (fun _ _=>1) (fun x y=>I x y*G x y)
      hO h₁ (fun x y=>abs_product (hI x y) (hG x y))
    exact Extraction.OpBound.congr' h (fun x y => by simp only [side,Bool.false_eq_true,↓reduceIte];ring)
      (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring)
  · have h := Extraction.insertedMultipliers_opBound' hp2 hs ht O G I hO hG hI
    exact Extraction.OpBound.congr' h (fun x y => by simp only [side,Bool.false_eq_true,↓reduceIte];ring)
      (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring)
  · have h := Extraction.insertedMultipliers_opBound hp2 hs ht O G I hO hG hI
    exact Extraction.OpBound.congr' h (fun x y => by simp only [side,Bool.false_eq_true,↓reduceIte];ring)
      (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring)
  · have h := Extraction.insertedMultipliers_opBound hp2 hs ht (fun x y=>O x y*G x y) (fun _ _=>1) I
      (fun x y=>abs_product (hO x y) (hG x y)) h₁ hI
    exact Extraction.OpBound.congr' h (fun x y => by simp only [side,↓reduceIte];ring)
      (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring)

def selectLabel (i j : Fin 3) (x : TT p) : ZMod p×ZMod p := (x.1 i,x.2 j)

/-- Any bounded multiplier on the selected labels can be inserted into two
independent nonempty masks, at 16q times its supremum. The selected position
in each component appears at most once on the two ends of its chosen edge. -/
theorem inserted_masks (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (i j : Fin 3) (M N : Mask) (hm : M.Nonempty) (hn' : N.Nonempty)
    (hmE : M⊆PositiveRoots.Layer.crossEdges) (hnE : N⊆PositiveRoots.Layer.crossEdges)
    (W : ZMod p×ZMod p → ZMod p×ZMod p → ℝ) {C : ℝ} (hC : 0≤C) (hW : ∀ x y, |W x y|≤C)
    (f g : TT p → ℝ) :
    let t := graphLaw triangle hn
    let ν := t.product t
    |kernelForm ν ν (fun x y => monomial M x.1 y.1*monomial N x.2 y.2*W (selectLabel i j x) (selectLabel i j y)) f g|
      ≤16*C*(1/(p:ℝ))*nrm ν f*nrm ν g := by
  obtain ⟨e,he⟩ := hm
  obtain ⟨l,hl⟩ := hn'
  have ene : e.1≠e.2 := (mem_filter.mp (hmE he)).2
  have lne : l.1≠l.2 := (mem_filter.mp (hnE hl)).2
  apply recover h3 hn e.1 l.1 e.2 l.2 _ hC _ f g
  intro s t
  obtain ⟨O₁,I₁,o₁,i₁,fac₁⟩ := factor_mask he s.1 t.1
  obtain ⟨O₂,I₂,o₂,i₂,fac₂⟩ := factor_mask hl s.2 t.2
  let out (a k : Fin 3) (s : Arc p) (z : ZMod p) := unpack a s (if a=k then z else 0) k
  let inp (a b k : Fin 3) (s : Arc p) (z : ZMod p) := unpack b s (if a=k then 0 else z) k
  have input (a b k : Fin 3) (hab : a≠b) (t : Arc p) (x y : ZMod p) :
      inp a b k t (side (decide (a=k)) x y)=unpack b t y k := by
    by_cases h : a=k
    · subst k; unfold inp; rw [ite_eq_left rfl]; exact unpack_other b a hab _ _ _
    · simp [inp,side,h]
  have output (a k : Fin 3) (s : Arc p) (x y : ZMod p) :
      out a k s (side (decide (a=k)) x y)=unpack a s x k := by
    by_cases h : a=k
    · subst k;simp [out,side]
    · simp only [out,h,↓reduceIte];exact unpack_other a k (Ne.symm h) _ _ _
  let G (x y : ZMod p) := W (out e.1 i s.1 x,out l.1 j s.2 y) (inp e.1 e.2 i t.1 x,inp l.1 l.2 j t.2 y)
  have hs (a b : Fin 3) : sign (p:=p) a b=1 ∨ sign (p:=p) a b= -1 := by unfold sign;split <;> simp
  have m := matching (by omega : p≠2) (decide (e.1=i)) (decide (l.1=j)) (hs e.1 e.2) (hs l.1 l.2)
    (fun x y=>O₁ x*O₂ y) (fun x y=>I₁ x*I₂ y) G (fun x y=>abs_product (o₁ x) (o₂ y))
    (fun x y=>abs_product (i₁ x) (i₂ y)) (fun _ _=>hW _ _)
  apply Extraction.OpBound.congr' m _ rfl
  intro x y
  change _ = monomial M (unpack e.1 s.1 x.1) (unpack e.2 t.1 y.1)*
    monomial N (unpack l.1 s.2 x.2) (unpack l.2 t.2 y.2)*_
  rw [fac₁,fac₂]
  simp only [G,output,input _ _ _ ene,input _ _ _ lne,selectLabel,pack]
  ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Pinned
