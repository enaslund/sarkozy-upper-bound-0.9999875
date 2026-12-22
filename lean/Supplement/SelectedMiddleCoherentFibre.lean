module

public import Supplement.SelectedMiddleL20TiltPinDensity
public import Sarkozy.PositiveRoots.CoherentDiagonalRectangle

/-! The six-vertex acceptance rotation with an arbitrary marked observable.
This keeps the free ordered pair visible when the observable is a star trace. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
open Sarkozy.Labellings Sarkozy.Recentering CoreFibre
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem sum_distinct_pair (f : ZMod p×ZMod p→ℝ) :
    (∑ u,∑ v,if u=v then 0 else f (u,v)) = ∑ a : PairT (ZMod p), f a.val := by
  rw [←Finset.sum_subtype (univ.filter fun b : ZMod p×ZMod p => b.1≠b.2) (by simp) f,sum_filter,Fintype.sum_prod_type]
  simp only [ite_not]

noncomputable def freeMass (side : Bool) (b a : PairT (ZMod p)) (g : (Fin 4→ZMod p)→ℝ) : ℝ :=
  if h : Adm (marks side a.val b.val) then
    pairLaw.expect (fun s => Rk ⟨_,h⟩ s*g (fill side a.val s.val)) else 0

theorem pin_marked (h3 : p%4=3) (side : Bool) (a b : PairT (ZMod p)) (g : (Fin 4→ZMod p)→ℝ) :
    coreLaw.expect (fun C => if corePair side C=a then Rk C b*g C.val else 0) =
      (Fintype.card (PairT (ZMod p)):ℝ)/Fintype.card (CoreT (ZMod p))*freeMass side b a g := by
  classical
  let F (C : Fin 4→ZMod p) := if pairAt side C=a.val then entry b C*g C else 0
  have ad (C : CoreT (ZMod p)) : (if corePair side C=a then Rk C b*g C.val else 0)=F C.val := by
    have e : corePair side C=a ↔ pairAt side C.val=a.val := Subtype.ext_iff.trans (by rw [corePair_val])
    simp only [F,entry,C.property,dite_eq_left,e]
  have off (C : Fin 4→ZMod p) (h : ¬Adm C) : F C=0 := by simp [F,entry,h]
  have e (C : Fin 4→ZMod p) : (if Adm C then F C else 0)=F C := by by_cases h : Adm C <;> simp [h,off]
  rw [coreLaw,FiniteLaw.expect_uniform]
  simp only [ad]
  rw [←sum_subtype (univ.filter (fun C : Fin 4→ZMod p => Adm C)) (by simp) F,sum_filter]
  simp only [e,F,sum_pinned,filled_entry h3]
  let V := marks side a.val b.val
  change (∑ u,∑ v,(if Adm V then (if u=v then 0 else Kz u V*Kz v V) else 0)*g (fill side a.val (u,v)))/_ = _
  by_cases h : Adm V
  · have ec : (Fintype.card (PairT (ZMod p)):ℝ) ≠ 0 := by positivity
    simp only [h,ite_true,ite_mul,zero_mul]
    rw [sum_distinct_pair (fun s => Kz s.1 V*Kz s.2 V*g (fill side a.val s))]
    unfold freeMass
    change _ = _ * (if h' : Adm V then _ else _)
    rw [dite_eq_left h,pairLaw,FiniteLaw.expect_uniform]
    change _ = _ * ((∑ s : PairT (ZMod p),Kz s.val.1 V*Kz s.val.2 V*g (fill side a.val s.val))/_)
    field_simp
  · simp only [h,ite_false,zero_mul,sum_const_zero,zero_div]
    simp [freeMass,show ¬Adm (marks side a.val b.val) from h]

noncomputable def fibreRatio (p : ℕ) [Fact p.Prime] : ℝ :=
  (Fintype.card (PairT (ZMod p)):ℝ)^2/Fintype.card (CoreT (ZMod p))

theorem rotated (h3 : p%4=3) (side : Bool) (b : PairT (ZMod p)) (g : (Fin 4→ZMod p)→ℝ) :
    coreLaw.expect (fun C => Rk C b*g C.val)=fibreRatio p*pairLaw.expect (fun a => freeMass side b a g) := by
  classical
  have e (C : CoreT (ZMod p)) : Rk C b*g C.val =
      ∑ a : PairT (ZMod p),if corePair side C=a then Rk C b*g C.val else 0 := by simp
  rw [funext e,L20Cap.expect_sum']
  simp only [pin_marked h3,←mul_sum,pairLaw,FiniteLaw.expect_uniform,fibreRatio]
  have ec : (Fintype.card (PairT (ZMod p)):ℝ)≠0 := by positivity
  field_simp

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem ratio_upper (hp : 2^30 ≤ p) (h3 : p%4=3) : fibreRatio p ≤ 17 := by
  have H : (1048576:ℝ) ≤ p := by exact_mod_cast (show 1048576 ≤ p by omega)
  have c := card_coreT (p:=p) h3
  have ce : (Fintype.card (CoreT (ZMod p)):ℝ)=(p:ℝ)*(p-1)*(p-3)*(p-7)/16 := by linarith only [c]
  have h1p : (0:ℝ)<p-1 := by linarith only [H]
  have h3p : (0:ℝ)<p-3 := by linarith only [H]
  have h7p : (0:ℝ)<p-7 := by linarith only [H]
  have h169 : (0:ℝ)<p-169 := by linarith only [H]
  rw [fibreRatio,card_pairT,ZMod.card,ce,div_le_iff₀ (by positivity)]
  have h1 : 0 ≤ (p:ℝ)*(p-1) := by positivity
  have h2 : 0 ≤ (p:ℝ)*((p:ℝ)-169) := by positivity
  have h := mul_nonneg h1 (show 0 ≤ (17*((p:ℝ)-3)*(p-7)-16*(p:ℝ)*(p-1)) by nlinarith only [h2,H])
  linarith only [h]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
