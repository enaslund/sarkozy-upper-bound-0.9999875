module

public import Supplement.SelectedMiddleRootTiltCollisionRows
public import Supplement.SelectedMiddleRootTiltFrames

/-! The two distinct collision masks of the retained-component resummation.
All sums refer to the twelve actual physical labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Labellings Sarkozy.PositiveRoots
variable {p : ℕ} [Fact p.Prime]

def selectedSlots (j : Fin 3) : Finset L21.Half := {slot j.val,slot (j.val+3)}
def selectedPins (j : Fin 3) : Finset L21.Edge := selectedSlots j ×ˢ selectedSlots j
noncomputable def survivingPins : Finset L21.Edge := univ.filter fun e => e.1=e.2 ∨ (atIdx e.1).1≠(atIdx e.2).1
noncomputable def otherPins (j : Fin 3) : Finset L21.Edge := survivingPins \ selectedPins j

private theorem counts : ∀ j : Fin 3, ((selectedPins j).filter fun e => e.1=e.2).card=2 ∧
    ((selectedPins j).filter fun e => ¬e.1=e.2).card=2 ∧
    ((otherPins j).filter fun e => e.1=e.2).card=4 ∧ ((otherPins j).filter fun e => ¬e.1=e.2).card=16 := by decide +kernel

def hits (S : Finset L21.Edge) (x y : Chart (ZMod p)) := ∃ e ∈ S,x e.1=y e.2
noncomputable instance (S : Finset L21.Edge) (x y : Chart (ZMod p)) : Decidable (hits S x y) := Classical.propDecidable _

noncomputable def removed (S : Finset L21.Edge) (x y : Chart (ZMod p)) : ℝ :=
  if hits S x y then SpectralD.Cx.prodKer L21.cut x y else 0

private noncomputable def onePin (x : Chart (ZMod p)) (e : L21.Edge) (y : Chart (ZMod p)) : ℝ :=
  if y e.2=x e.1 then SpectralD.Cx.prodKer L21.cut x y else 0

private theorem ident : ∀ a : L21.Half,(if (atIdx a).1 then even (atIdx a).2 else odd (atIdx a).2)=a := by decide +kernel

private theorem pin_prices (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (hx : good x) (e : L21.Edge) :
    let q := 1/(p:ℝ)
    (softLaw hn).expect (onePin x e) ≤
      if e.1=e.2 then 64*Layer.MPhi q*q else 4*Layer.dMu q^2*(1+q)^5*q := by
  let t := atIdx e.2
  have hp := soft_pin_prices h3 hn x hx t.1 t.2 (x e.1)
  have hv (y : Chart (ZMod p)) : (if t.1 then (charts y).1 else (charts y).2) t.2=y e.2 := by
    have he := ident e.2
    change (if t.1 then even t.2 else odd t.2)=e.2 at he
    cases h : t.1 <;> simp only [h,Bool.false_eq_true,↓reduceIte] at he ⊢ <;> exact congrArg y he
  simp only [hv] at hp
  split
  · exact hp.2
  · exact hp.1

private theorem mass_bound (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (hx : good x) (S : Finset L21.Edge) :
    let q := 1/(p:ℝ)
    (softLaw hn).expect (removed S x) ≤
      ((S.filter fun e => e.1=e.2).card:ℝ)*(64*Layer.MPhi q*q) +
      ((S.filter fun e => ¬e.1=e.2).card:ℝ)*(4*Layer.dMu q^2*(1+q)^5*q) := by
  let μ := softLaw hn
  let q := 1/(p:ℝ)
  have hprod (y : Chart (ZMod p)) : 0 ≤ SpectralD.Cx.prodKer L21.cut x y := by
    rw [product_components h3]; exact mul_nonneg (phi_nonneg _ _) (phi_nonneg _ _)
  have hpin (e : L21.Edge) (y : Chart (ZMod p)) : 0 ≤ onePin x e y := by
    unfold onePin; split <;> first | exact hprod _ | rfl
  calc _ ≤ μ.expect (fun y => ∑ e ∈ S,onePin x e y) := by
         apply μ.expect_mono
         intro y
         unfold removed
         split
         · rename_i h
           obtain ⟨e,he,heq⟩ := h
           have b := single_le_sum (f:=fun a => onePin x a y) (fun a _ => hpin a y) he
           rwa [show onePin x e y=_ from ite_eq_left heq.symm] at b
         · exact sum_nonneg fun a _ => hpin a y
       _ = ∑ e ∈ S,μ.expect (onePin x e) := Peyre.expect_sum _ _ _
       _ ≤ ∑ e ∈ S,if e.1=e.2 then 64*Layer.MPhi q*q else 4*Layer.dMu q^2*(1+q)^5*q :=
         sum_le_sum fun e _ => pin_prices h3 hn x hx e
       _ = _ := by rw [sum_ite]; simp only [sum_const,nsmul_eq_mul]; rfl

/-- The score-independent cost `C₀q` from two twin pins and two
cross-component pins, including every intersection. -/
theorem selected_removed_row (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (hx : good x) (j : Fin 3) :
    let q := 1/(p:ℝ)
    (softLaw hn).expect (removed (selectedPins j) x) ≤ (128*Layer.MPhi q+8*Layer.dMu q^2*(1+q)^5)*q := by
  have h := mass_bound h3 hn x hx (selectedPins j)
  rw [(counts j).1,(counts j).2.1] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h.trans_eq (by ring)

/-- The remaining four twin pins and sixteen cross-component pins, before
weighting by the ordinary four-distinct-label score bound. -/
theorem other_removed_row (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (hx : good x) (j : Fin 3) :
    let q := 1/(p:ℝ)
    (softLaw hn).expect (removed (otherPins j) x) ≤ (256*Layer.MPhi q+64*Layer.dMu q^2*(1+q)^5)*q := by
  have h := mass_bound h3 hn x hx (otherPins j)
  rw [(counts j).2.2.1,(counts j).2.2.2] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h.trans_eq (by ring)

private theorem indexed : ∀ a b : L21.Half, atIdx a=atIdx b → a=b := by decide +kernel

/-- Every nonzero configuration with a cross collision is covered by the
selected pins or the other twenty pins. Cross coincidences at different sites
of the same component force its six-cycle to vanish. -/
theorem collision_covered (h3 : p%4=3) (x y : Chart (ZMod p)) (hx : good x)
    (j : Fin 3) (hprod : SpectralD.Cx.prodKer L21.cut x y≠0)
    (hd : ¬Disjoint (univ.image x) (univ.image y)) : hits (selectedPins j) x y ∨ hits (otherPins j) x y := by
  rw [not_disjoint_iff] at hd
  obtain ⟨v,hv,hw⟩ := hd
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  obtain ⟨b,_,he⟩ := mem_image.mp hw
  by_cases hsel : (a,b) ∈ selectedPins j
  · exact Or.inl ⟨(a,b),hsel,he.symm⟩
  apply Or.inr
  refine ⟨(a,b),mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hsel⟩,he.symm⟩
  by_contra! hb
  obtain ⟨hab,hside⟩ := hb
  have hneq : (atIdx a).2≠(atIdx b).2 := fun h => hab (indexed _ _ (Prod.ext hside h))
  have ha := ident a
  have hb := ident b
  have hcomp := (mem_half x).1 hx
  rw [product_components h3] at hprod
  cases hs : (atIdx a).1 <;> rw [←hside,hs] at hb <;> rw [hs] at ha <;>
    simp only [Bool.false_eq_true,↓reduceIte] at ha hb
  · apply (mul_ne_zero_iff.mp hprod).2
    exact phi_zero_of_offdiag h3 _ _ hcomp.2.1 hneq
      (show x (odd (atIdx a).2)=y (odd (atIdx b).2) by rw [ha,hb,he])
  · apply (mul_ne_zero_iff.mp hprod).1
    exact phi_zero_of_offdiag h3 _ _ hcomp.1 hneq
      (show x (even (atIdx a).2)=y (even (atIdx b).2) by rw [ha,hb,he])

theorem distinct_score (w : WeilBound (ZMod p)) (j : Fin 3) (x y : Chart (ZMod p))
    (hx : good x) (hy : good y) (hd : ¬hits (selectedPins j) x y) :
    |score j x y| ≤ Layer.BH (1/Real.sqrt (p:ℝ)) := by
  let a := slot (j.val:ZMod 6)
  let b := slot (j.val+3:ZMod 6)
  have hab : a≠b := (by decide +kernel : ∀ i : Fin 3,slot (i.val:ZMod 6)≠slot (i.val+3:ZMod 6)) j
  have hinj {s : Chart (ZMod p)} (hs : good s) : Function.Injective s :=
    fun i k e => ((mem_injLabellings_iff_feasible _ _).1 hs).1 i (mem_univ _) k (mem_univ _) e
  have p₁ : a∈selectedSlots j := mem_insert_self _ _
  have p₂ : b∈selectedSlots j := mem_insert_of_mem (mem_singleton_self _)
  have ne (v v' : L21.Half) (hv : v∈selectedSlots j) (hv' : v'∈selectedSlots j) : x v≠y v' :=
    fun h => hd ⟨(v,v'),mem_product.mpr ⟨hv,hv'⟩,h⟩
  have h := four_distinct_score w ((hinj hx).ne hab) (ne a a p₁ p₁) (ne a b p₁ p₂)
    (ne b a p₂ p₁) (ne b b p₂ p₂) ((hinj hy).ne hab)
  rw [ZMod.card] at h
  exact h

/-- The complete physical row price `Ccr q` for the remaining cross
coincidences, when the selected four labels are distinct and both halves are
feasible. This is the mask that survives compression to the injective half. -/
theorem weighted_other_row (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (hx : good x) (j : Fin 3) (u : ℝ) (hu : 0≤u) :
    let q := 1/(p:ℝ)
    let r := 1/Real.sqrt (p:ℝ)
    (softLaw hn).expect (fun y => if good y ∧ ¬hits (selectedPins j) x y
      then removed (otherPins j) x y*(1+u*score j x y)^2 else 0) ≤ Layer.Ccr u q r*q := by
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let μ := softLaw hn
  let E := removed (otherPins j) x
  have hE (y : Chart (ZMod p)) : 0≤E y := by
    dsimp only [E,removed]
    split
    · rw [product_components h3]; exact mul_nonneg (phi_nonneg _ _) (phi_nonneg _ _)
    · exact le_refl _
  have hr0 : 0≤r := by dsimp only [r]; positivity
  have hB0 : 0≤Layer.BH r := by unfold Layer.BH; positivity
  have hF0 : 0≤Layer.FU u r := by unfold Layer.FU; positivity
  calc _ ≤ μ.expect (fun y => E y*Layer.FU u r) := by
         apply μ.expect_mono
         intro y
         split
         · rename_i h
           have hsc := distinct_score w j x y hx h.1 h.2
           have hpos := (abs_le.mp hsc).2
           have hs : score j x y^2 ≤ Layer.BH r^2 :=
             (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hsc 2)
           apply mul_le_mul_of_nonneg_left _ (hE y)
           unfold Layer.FU
           linarith only [mul_le_mul_of_nonneg_left hpos (show 0≤2*u by positivity),
             mul_le_mul_of_nonneg_left hs (sq_nonneg u)]
         · exact mul_nonneg (hE _) hF0
       _ = μ.expect E*Layer.FU u r := μ.expect_mul_const _ _
       _ ≤ ((256*Layer.MPhi q+64*Layer.dMu q^2*(1+q)^5)*q)*Layer.FU u r :=
         mul_le_mul_of_nonneg_right (other_removed_row h3 hn x hx j) hF0
       _ = Layer.Ccr u q r*q := by unfold Layer.Ccr; ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
