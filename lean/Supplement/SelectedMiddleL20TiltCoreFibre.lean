module

public import Supplement.SelectedMiddleL20TiltSpikes

/-! A core score pins two coordinates. Each free coordinate must realize four
prescribed Paley signs, and the two uniform cube coordinates factor. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.Recentering Sarkozy.PartV

variable {p : ℕ} [Fact p.Prime]

def pairAt (side : Bool) (C : Fin 4→ZMod p) : ZMod p×ZMod p :=
  if side then (C 2,C 3) else (C 0,C 1)

def marks (side : Bool) (a b : ZMod p×ZMod p) : Fin 4→ZMod p :=
  if side then ![a.1,a.2,b.1,b.2] else ![b.1,b.2,a.1,a.2]

theorem marks_injective (side : Bool) (a b : PairT (ZMod p))
    (h : a.val.1≠b.val.1 ∧ a.val.1≠b.val.2 ∧ a.val.2≠b.val.1 ∧ a.val.2≠b.val.2) :
    Function.Injective (marks side a.val b.val) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have ha := a.property
  have hb := b.property
  intro i j e
  cases side <;> fin_cases i <;> fin_cases j <;> simp_all [marks,Ne.symm]

private theorem K_nonneg (z : ZMod p) (C : Fin 4→ZMod p) : 0≤Kz z C := by
  have b (y : ZMod p) : -1≤chi y ∧ chi y≤1 := by
    by_cases hy : y=0
    · simp [hy,chi_zero]
    · rcases chi_of_ne hy with he|he <;> rw [he] <;> norm_num
  rw [Kz_four]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [(b (z-C 0)).2]) (by linarith only [(b (z-C 1)).2]))
    (by linarith only [(b (z-C 2)).1])) (by linarith only [(b (z-C 3)).1])

private theorem accepted_value {z : ZMod p} {V : Fin 4→ZMod p} (hz : Accepts z V) : Kz z V=16 := by
  rw [Kz_four,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]; norm_num

noncomputable def cover (side : Bool) (a b : ZMod p×ZMod p) (C : Fin 4→ZMod p) : ℝ :=
  if pairAt side C=a then Kz (pairAt (!side) C).1 (marks side a b)*Kz (pairAt (!side) C).2 (marks side a b) else 0

theorem cover_nonneg (side : Bool) (a b : ZMod p×ZMod p) (C : Fin 4→ZMod p) : 0≤cover side a b C := by
  unfold cover; split <;> first | exact mul_nonneg (K_nonneg _ _) (K_nonneg _ _) | rfl

theorem pointwise (h3 : p%4=3) (side : Bool) (a : ZMod p × ZMod p) (b : PairT (ZMod p)) (C : CoreT (ZMod p)) :
    (if pairAt side C.val=a then Rk C b else 0) ≤ cover side a b.val C.val := by
  classical
  by_cases ha : pairAt side C.val=a
  · rw [ite_eq_left ha]
    by_cases hR : Rk C b=0
    · rw [hR]; exact cover_nonneg .. 
    have hm := JointRows.PaleyGauss.chi_neg_one h3
    have hb : Accepts b.val.1 C.val ∧ Accepts b.val.2 C.val := by
      unfold Rk at hR
      exact ⟨(Kz_dichotomy hm C.property _).resolve_right (fun e => (mul_ne_zero_iff.mp hR).1 e.2) |>.1,
        (Kz_dichotomy hm C.property _).resolve_right (fun e => (mul_ne_zero_iff.mp hR).2 e.2) |>.1⟩
    obtain ⟨ca,cb,cc,cd⟩ := ((adm_iff_isAdm _).mp C.property).2.2
    have c20 := (chi_eq_one_iff _).mpr ca
    have c30 := (chi_eq_one_iff _).mpr cb
    have c21 := (chi_eq_one_iff _).mpr cc
    have c31 := (chi_eq_one_iff _).mpr cd
    have swap1 {v z : ZMod p} (e : chi (v-z)=1) : chi (z-v)= -1 := by rw [chi_sub_comm hm,e]
    have swap2 {v z : ZMod p} (e : chi (v-z)= -1) : chi (z-v)=1 := by rw [chi_sub_comm hm,e]; norm_num
    subst a
    have H : Accepts (pairAt (!side) C.val).1 (marks side (pairAt side C.val) b.val) ∧
        Accepts (pairAt (!side) C.val).2 (marks side (pairAt side C.val) b.val) := by
      cases side
      · exact ⟨⟨swap1 hb.1.2.2.1,swap1 hb.2.2.2.1,c20,c21⟩,
          ⟨swap1 hb.1.2.2.2,swap1 hb.2.2.2.2,c30,c31⟩⟩
      · exact ⟨⟨swap1 c20,swap1 c30,swap2 hb.1.1,swap2 hb.2.1⟩,
          ⟨swap1 c21,swap1 c31,swap2 hb.1.2.1,swap2 hb.2.2.1⟩⟩
    rw [cover,ite_eq_left rfl,accepted_value H.1,accepted_value H.2]
    unfold Rk
    rw [accepted_value hb.1,accepted_value hb.2]
  · simp only [ha,cover,ite_false,le_refl]

theorem cube_cover (side : Bool) (a b : ZMod p×ZMod p) :
    (cube p (Fin 4)).expect (cover side a b) = (p:ℝ)⁻¹^2*Kbar (marks side a b)^2 := by
  have exp (f : (Fin 4→ZMod p)→ℝ) : (cube p (Fin 4)).expect f=(∑ x,f x)/(p:ℝ)^4 := by
    unfold FiniteLaw.expect cube FiveType.Blocks.blockLaw fieldLaw FiniteLaw.uniform
    simp only [ZMod.card,prod_const,card_univ,Fintype.card_fin,←mul_sum]; rw [inv_pow]; ring
  have S : (∑ C,cover side a b C) = (∑ z,Kz z (marks side a b))^2 := by
    rw [←(fourEquiv (p:=p)).symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rcases a with ⟨s,t⟩
    cases side
    · change (∑ i : ZMod p, ∑ j : ZMod p, ∑ k : ZMod p, ∑ l : ZMod p,
        if (i,j)=(s,t) then Kz k _*Kz l _ else 0)=_
      simp [Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,←mul_sum,←sum_mul,pow_two]
    · change (∑ i : ZMod p, ∑ j : ZMod p, ∑ k : ZMod p, ∑ l : ZMod p,
        if (k,l)=(s,t) then Kz i _*Kz j _ else 0)=_
      simp [Prod.mk.injEq,ite_and,←mul_sum,←sum_mul,pow_two]
  rw [exp,S,Kbar,ZMod.card]
  ring

variable [Nonempty (CoreT (ZMod p))]

theorem pin_rectangle (h3 : p%4=3) (hp : 7<p) (w : WeilBound (ZMod p)) (side : Bool)
    (a : ZMod p×ZMod p) (b : PairT (ZMod p)) (hi : Function.Injective (marks side a b.val)) :
    coreLaw.expect (fun C => if pairAt side C.val=a then Rk C b else 0) ≤
      coreCubeDensity p*(p:ℝ)⁻¹^2*(1+etaL (ZMod p))^2 := by
  have hη := Kbar_dev (by rw [ZMod.ringChar_zmod_n]; omega : ringChar (ZMod p)≠2) w hi
  have h0 : 0≤Kbar (marks side a b.val) := div_nonneg (sum_nonneg (fun z _ => K_nonneg z _)) (by positivity)
  have h := (coreLaw.expect_mono (pointwise h3 side a b)).trans (coreLaw_cube_comparison h3 hp _ (cover_nonneg side a b.val))
  rw [cube_cover] at h
  have hh : Kbar (marks side a b.val)≤1+etaL (ZMod p) := by
    have H := (abs_le.mp hη).2
    unfold etaL
    linarith only [H]
  exact h.trans (((mul_assoc _ _ _).symm.le).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hh 2)
    (mul_nonneg (coreCubeDensity_pos hp).le (sq_nonneg _))))

def corePair (side : Bool) (C : CoreT (ZMod p)) : PairT (ZMod p) :=
  if side then cPr C else aPr C

omit [Nonempty (CoreT (ZMod p))] in
theorem corePair_val (side : Bool) (C : CoreT (ZMod p)) : (corePair side C).val=pairAt side C.val := by
  cases side <;> rfl

/-- A core matching event can use either ordering of the two pinned labels. -/
theorem match_rectangle (h3 : p%4=3) (hp : 7<p) (w : WeilBound (ZMod p))
    (side : Bool) (a b : PairT (ZMod p))
    (h : a.val.1≠b.val.1 ∧ a.val.1≠b.val.2 ∧ a.val.2≠b.val.1 ∧ a.val.2≠b.val.2) :
    coreLaw.expect (fun C => if matchPair a (corePair side C) then Rk C b else 0) ≤
      2*(coreCubeDensity p*(p:ℝ)⁻¹^2*(1+etaL (ZMod p))^2) := by
  let pin (u : PairT (ZMod p)) (C : CoreT (ZMod p)) := if pairAt side C.val=u.val then Rk C b else 0
  have E (C : CoreT (ZMod p)) : (if matchPair a (corePair side C) then Rk C b else 0) ≤
      pin a C+pin (swapPair a) C := by
    have R := CoherentFrame.Rk_nonneg_actual h3 C b
    have H (v : PairT (ZMod p)) : corePair side C = v ↔ pairAt side C.val=v.val :=
      Subtype.ext_iff.trans (by rw [corePair_val])
    unfold matchPair pin
    simp only [H]
    split_ifs <;> simp_all
  have A := pin_rectangle h3 hp w side a.val b (marks_injective side a b h)
  have B := pin_rectangle h3 hp w side (swapPair a).val b
    (marks_injective side (swapPair a) b ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩)
  have eq := coreLaw.expect_mono E
  rw [FiniteLaw.expect_add] at eq
  exact eq.trans ((add_le_add A B).trans_eq (by ring))

variable [Nonempty (PairT (ZMod p))]
open Protected.PrivatePin (fullLaw)

noncomputable def price (p : ℕ) [Fact p.Prime] :=
  rectangleMassUpper p*(2*(coreCubeDensity p*(p:ℝ)⁻¹^2*(1+etaL (ZMod p))^2))

theorem spike_row (h3 : p%4=3) (hp : 7<p) (w : WeilBound (ZMod p)) (side : Bool) (x : Full p) (hx : Avoid x) :
    (fullLaw p).expect (fun y => if matchPair (corePair (!side) x.1) (corePair side y.1) then Ksoft x y else 0) ≤
      price p := by
  let a := corePair (!side) x.1
  let M (C : CoreT (ZMod p)) := if matchPair a (corePair side C) then Rk C x.2 else 0
  have H : a.val.1≠x.2.val.1 ∧ a.val.1≠x.2.val.2 ∧ a.val.2≠x.2.val.1 ∧ a.val.2≠x.2.val.2 := by
    cases side
    · exact ⟨(hx.1 2).symm,(hx.2 2).symm,(hx.1 3).symm,(hx.2 3).symm⟩
    · exact ⟨(hx.1 0).symm,(hx.2 0).symm,(hx.1 1).symm,(hx.2 1).symm⟩
  have E (C : CoreT (ZMod p)) : pairLaw.expect (fun b => if matchPair a (corePair side C) then Ksoft x (C,b) else 0)=
      rmass x.1*M C := by
    by_cases hs : matchPair a (corePair side C)
    · simp only [hs,ite_true,Ksoft,FiniteLaw.expect_mul_const,M]; rfl
    · simp [hs,M]
  rw [fullLaw,FiniteLaw.expect_product]
  change coreLaw.expect (fun C => pairLaw.expect (fun b => if matchPair a (corePair side C) then Ksoft x (C,b) else 0))≤_
  simp only [E,FiniteLaw.expect_const_mul]
  have hr : rmass x.1 ≤ rectangleMassUpper p := by
    simpa only [rectangleMassUpper,ZMod.card] using rmass_le (JointRows.PaleyGauss.chi_neg_one h3)
      (by rw [ZMod.ringChar_zmod_n]; omega) w x.1
  exact mul_le_mul hr (match_rectangle h3 hp w side a x.2 H)
    (coreLaw.expect_nonneg fun C => by unfold M; split <;> first | exact CoherentFrame.Rk_nonneg_actual h3 _ _ | rfl)
    rectangleMassUpper_nonneg

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
