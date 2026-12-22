module

public import Supplement.SelectedMiddleRootTiltTriangles
public import Supplement.SelectedMiddleL10Triangles
public import Sarkozy.SpectralD.CxExpansion

/-! The two actual six-cycle factors in the L21 cross kernel, with the
unweighted row estimate of the component lemma. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles

open Finset Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.PositiveRoots

variable {p : ℕ} [Fact p.Prime]

/-- The two edges arriving at the selected column of a component. -/
noncomputable def column (x : Config (ZMod p)) (j : Fin 3) (z : ZMod p) : ℝ :=
  (1+chi (z-x (j+2)))*(1-chi (z-x (j+1)))

noncomputable def phi (x y : Config (ZMod p)) : ℝ := ∏ j,column x j (y j)

private def vert (c : Bool) (i : Fin 3) := if c then even i else odd i
private def pair (t : Bool×Fin 3×Bool) : L21.Edge :=
  (vert t.1 (t.2.1 + if t.2.2 then 2 else 1),vert t.1 t.2.1)

private theorem layout : Function.Injective pair ∧ L21.cut.crossPairs=univ.image pair ∧
    ∀ t,L21.cut.sgn (pair t).1 (pair t).2=(if t.2.2 then 1 else -1) := by decide +kernel

/-- The actual product before cross-injectivity is exactly one six-cycle on
each of the two triangle components. -/
theorem product_components (h3 : p%4=3) (x y : Chart (ZMod p)) :
    SpectralD.Cx.prodKer L21.cut x y =
      phi (charts x).1 (charts y).1 * phi (charts x).2 (charts y).2 := by
  let e (t : Bool×Fin 3×Bool) := if t.2.2 then 1+chi (y (vert t.1 t.2.1)-x (vert t.1 (t.2.1+2)))
    else 1-chi (y (vert t.1 t.2.1)-x (vert t.1 (t.2.1+1)))
  have ht (t : Bool×Fin 3×Bool) : (1:ℝ)+
      quadraticChar (ZMod p) (Spectral.sgnF L21.cut (pair t).1 (pair t).2*(y (pair t).2-x (pair t).1))=e t := by
    obtain ⟨c,j,s⟩ := t
    unfold Spectral.sgnF
    rw [layout.2.2]
    cases s
    · simp only [Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_one,neg_one_mul]
      change 1+chi (-_) = 1-chi _
      rw [chi_neg (JointRows.PaleyGauss.chi_neg_one h3)]; rfl
    · simp only [↓reduceIte,Int.cast_one,one_mul]; rfl
  unfold SpectralD.Cx.prodKer
  rw [layout.2.1,prod_image layout.1.injOn,prod_congr rfl (fun t _ => ht t)]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,e,phi,column,charts,Equiv.coe_fn_mk,Function.comp_apply,vert,
    Bool.false_eq_true,↓reduceIte]

/-- The physical raw cross kernel restricts this product to disjoint halves. -/
theorem physical_components (h3 : p%4=3) (x y : Chart (ZMod p)) :
    2^L21.cut.crossPairs.card*L21.cut.cutK x y =
      if Disjoint (univ.image x) (univ.image y) then
        phi (charts x).1 (charts y).1*phi (charts x).2 (charts y).2 else 0 := by
  rw [SpectralD.Cx.cutK_expansion L21.cut (by omega)]
  unfold SpectralD.Cx.collKer
  rw [product_components h3]
  split <;> simp

theorem column_nonneg (x : Config (ZMod p)) (j : Fin 3) (z : ZMod p) : 0 ≤ column x j z := by
  unfold column
  exact mul_nonneg (by linarith only [(abs_le.mp (abs_chi_le_one (z-x (j+2)))).1])
    (sub_nonneg.mpr (abs_le.mp (abs_chi_le_one _)).2)

theorem phi_nonneg (x y : Config (ZMod p)) : 0 ≤ phi x y := prod_nonneg fun j _ => column_nonneg x j _

/-- The exact two-edge integral for every injective output triangle. -/
theorem column_sum (hp2 : p≠2) (x : Config (ZMod p)) (hx : Function.Injective x) (j : Fin 3) :
    ∑ z,column x j z = (p:ℝ)+1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hne := hx.ne ((by decide +kernel : ∀ i : Fin 3,i+2 ≠ i+1) j)
  have e (z : ZMod p) : column x j z = 1+chi (z-x (j+2))-chi (z-x (j+1))-
      chi (z-x (j+2))*chi (z-x (j+1)) := by unfold column; ring
  simp only [e,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    sum_chi_shift hF,sum_chi_mul_chi hF,hne,↓reduceIte,add_zero,sub_zero,sub_neg_eq_add]

theorem phi_sum (hp2 : p≠2) (x : Config (ZMod p)) (hx : Function.Injective x) :
    ∑ y,phi x y = ((p:ℝ)+1)^3 := by
  rw [show (∑ y,phi x y) = ∏ j,∑ z,column x j z from (Fintype.prod_sum (column x)).symm]
  simp only [column_sum hp2 x hx,prod_const,card_univ,Fintype.card_fin]

private def encode (x : Config (ZMod p)) : ZMod p × L10.Triangles.Shape (ZMod p) :=
  (x 0,⟨x 1-x 0,x 2-x 0⟩)

private def decode (a : ZMod p × L10.Triangles.Shape (ZMod p)) : Config (ZMod p) :=
  ![a.1,a.1+a.2.1,a.1+a.2.2]

private theorem dec_enc (x : Config (ZMod p)) : decode (encode x)=x := by
  have h (a b : ZMod p) : a+(b-a)=b := by ring
  funext i; fin_cases i
  · rfl
  · exact h _ _
  · exact h _ _

private theorem enc_dec (a : ZMod p × L10.Triangles.Shape (ZMod p)) : encode (decode a)=a := by
  have h (a b : ZMod p) : a+b-a=b := by ring
  obtain ⟨a,d,e⟩ := a; simp [decode,encode,h]

private theorem triangle_edges (x : Config (ZMod p)) : x ∈ injLabellings (ZMod p) triangle ↔
    ∀ j,quadraticChar (ZMod p) (x (j+1)-x j)=1 := by
  rw [mem_injLabellings_iff_feasible]
  constructor
  · intro h j
    exact h.2 (j,j+1) (mem_filter.mpr ⟨mem_univ _,rfl⟩) (mem_univ _) (mem_univ _)
  · intro h
    have ne (j : Fin 3) : x j≠x (j+1) := by
      intro he
      exact zero_ne_one (by simpa only [he,sub_self,quadraticChar_zero] using h j)
    constructor
    · intro a _ b _ he
      have hc := (by decide +kernel : ∀ a b : Fin 3, a=b ∨ a=b+1 ∨ b=a+1) a b
      rcases hc with h|h|h
      · exact h
      · exact False.elim (ne b (he.symm.trans (congrArg x h)))
      · exact False.elim (ne a (he.trans (congrArg x h)))
    · rintro ⟨a,b⟩ he _ _
      have e : b=a+1 := (mem_filter.mp he).2
      subst b
      exact h a

private theorem encoded_valid (x : Config (ZMod p)) : (encode x).2 ∈ L10.Triangles.shapes (ZMod p) ↔
    x ∈ injLabellings (ZMod p) triangle := by
  rw [triangle_edges]
  change Sigma.mk (x 1-x 0) (x 2-x 0) ∈ (L10.Triangles.out (ZMod p)).sigma L10.Triangles.paths ↔ _
  simp only [mem_sigma,L10.Triangles.out,L10.Triangles.paths,mem_filter,mem_univ,true_and,sub_sub_sub_cancel_right,zero_sub]
  change (quadraticChar (ZMod p) ((x 1-x 0)-0)=1 ∧ quadraticChar (ZMod p) (x 2-x 1)=1 ∧
    quadraticChar (ZMod p) (-(x 2-x 0))=1) ↔ _
  have simplify (a b c : ZMod p) :
      (quadraticChar (ZMod p) ((b-a)-0)=1 ∧ quadraticChar (ZMod p) (c-b)=1 ∧ quadraticChar (ZMod p) (-(c-a))=1) ↔
      (quadraticChar (ZMod p) (b-a)=1 ∧ quadraticChar (ZMod p) (c-b)=1 ∧ quadraticChar (ZMod p) (a-c)=1) := by
    exact iff_of_eq (congrArg₂ (fun s t : ZMod p => quadraticChar (ZMod p) s=1 ∧
      quadraticChar (ZMod p) (c-b)=1 ∧ quadraticChar (ZMod p) t=1) (sub_zero (b-a)) (neg_sub c a))
  apply Iff.trans (simplify (x 0) (x 1) (x 2))
  constructor
  · rintro ⟨a,b,c⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨h 0,h 1,h 2⟩

/-- Exact cardinality of the triangle support, including all translations. -/
theorem triangle_card (h3 : p%4=3) :
    8*((injLabellings (ZMod p) triangle).card:ℝ) = (p:ℝ)*((p:ℝ)-1)*((p:ℝ)+1) := by
  let S := injLabellings (ZMod p) triangle
  have e : S.image encode=univ ×ˢ L10.Triangles.shapes (ZMod p) := by
    ext a
    rw [mem_image,mem_product]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_univ _,(encoded_valid x).2 hx⟩
    · rintro ⟨_,ha⟩
      refine ⟨decode a,(encoded_valid _).1 ?_,enc_dec a⟩
      rwa [enc_dec]
  have hcard := congrArg card e
  rw [card_image_of_injective _ (Function.LeftInverse.injective dec_enc),card_product,card_univ,ZMod.card] at hcard
  have hS := L10.Triangles.shape_count (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (by rwa [ZMod.card])
  rw [ZMod.card] at hS
  have hc : (8:ℝ)*((L10.Triangles.shapes (ZMod p)).card:ℝ) = ((p:ℝ)-1)*((p:ℝ)+1) := by exact_mod_cast hS
  change 8*(S.card:ℝ)=_
  rw [hcard,Nat.cast_mul]; linarith only [congrArg (fun a : ℝ => p*a) hc]

/-- A cross-collision off the diagonal of a triangle component has zero soft
weight. Its third vertex forces one of the two factors in that column to vanish. -/
theorem phi_zero_of_offdiag (h3 : p%4=3) (x y : Config (ZMod p)) (hx : x ∈ injLabellings (ZMod p) triangle)
    {i j : Fin 3} (hij : i≠j) (he : x i=y j) : phi x y=0 := by
  apply prod_eq_zero (mem_univ j)
  have hs := (triangle_edges x).1 hx (j+1)
  have heq := (by decide +kernel : ∀ k : Fin 3,k+1+1=k+2) j
  rw [heq] at hs
  have hchar : chi (x (j+2)-x (j+1)) = 1 := by
    unfold chi; rw [hs]; norm_num
  have cases' := (by decide +kernel : ∀ a b : Fin 3, a≠b → a=b+1 ∨ a=b+2) i j hij
  rcases cases' with h|h <;> subst i <;> rw [←he] <;> unfold column
  · rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) (x (j+1)) (x (j+2)),hchar]; ring
  · rw [hchar]; ring

/-- The paper's `M_Φ` bound on the row of the actual component graph law. -/
theorem phi_row (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (x : Config (ZMod p)) (hx : Function.Injective x) :
    (graphLaw triangle hn).expect (phi x) ≤ Layer.MPhi (1/(p:ℝ)) := by
  let S := injLabellings (ZMod p) triangle
  have hS : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  rw [Cuts.SpecData.graphLaw_expect']
  have hs := sum_le_sum_of_subset_of_nonneg (show S⊆univ from subset_univ _) (fun y _ _ => phi_nonneg x y)
  rw [phi_sum (by omega) x hx] at hs
  apply (div_le_div_of_nonneg_right hs hS.le).trans
  have hc := triangle_card h3
  change 8*(S.card:ℝ)=_ at hc
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hne : (p:ℝ)^2-1≠0 := by nlinarith only [hp1,mul_pos (sub_pos.mpr hp1) (by linarith only [hp0] : 0<(p:ℝ)+1)]
  have hden : 1-(1/(p:ℝ))^2 ≠ 0 := by
    field_simp [hp0.ne']; exact div_ne_zero hne (pow_ne_zero _ hp0.ne')
  apply le_of_eq
  rw [show (S.card:ℝ)=(p:ℝ)*(p-1)*(p+1)/8 by linarith only [hc]]
  unfold Layer.MPhi Layer.dMu
  have hplus : (p:ℝ)+1≠0 := by linarith only [hp0]
  field_simp [hp0.ne',hden,hne,sub_ne_zero.mpr hp1.ne',hplus]
  ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
