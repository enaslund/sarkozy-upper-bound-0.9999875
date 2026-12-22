module

public import Supplement.SelectedUpperRowDegreePrices

/-! The physical middle density and conditional marginal of the reserved
upper rows, obtained by completing injective graph labellings along the
selected vertex orders. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RowCounts.Reserved

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.BlockInputs
  Sarkozy.UpperRecords Sarkozy.TailCorr Sarkozy.FiveType Sarkozy.FiveType.TwoCoord

variable {p : ℕ} [Fact p.Prime]

private theorem frame {W Q V : Type} [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q]
    (G₁ G₂ : OrientedGraph W) (n₁ : (injLabellings (ZMod p) G₁).Nonempty)
    (n₂ : (injLabellings (ZMod p) G₂).Nonempty) (e : Fin 3 × V ≃ W) (c : Q ≃ V) (he : FrameEdges G₁ G₂ e)
    (E F : FiniteLaw (Fin 3 → Q → ZMod p))
    (lawE : E = (graphLaw G₂ n₂).map (rowRead e c))
    (lawF : F = (graphLaw G₁ n₁).map (rowRead e c)) (hs : GamSupported E F)
    {m₁ m₂ r₁ r₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hc₁ : CountRatio G₁ (rowSet e 1) p m₁) (hc₂ : CountRatio G₂ (rowSet e 1) p m₂)
    (hc₃ : CountRatio G₁ (offSet e 2) p r₁) (hc₄ : CountRatio G₂ (offSet e 2) p r₂)
    (b : Q → ZMod p) (hb : (nuOf E).weight b ≠ 0) :
    ((m₁*m₂)⁻¹ ≤ midDens E F b ∧ midDens E F b ≤ m₁*m₂) ∧
      nrm (nubOf E b) (fun x => kone (nubOf E b) (foldUnit E F b) x-1) ≤ r₁*r₂-1 := by
  have hmid : (m₁*m₂)⁻¹ ≤ midDens E F b ∧ midDens E F b ≤ m₁*m₂ := by
    rw [midDens_eq_ratio E F hs hb]
    apply mass_bounds _ _ (mul_pos hm₁ hm₂) _ b hb
    have eF : nuOf F = (graphLaw G₁ n₁).map (fun y => rowRead e c y 1) := by rw [nuOf,lawF,map_map']; rfl
    have eE : nuOf E = (graphLaw G₂ n₂).map (fun y => rowRead e c y 1) := by rw [nuOf,lawE,map_map']; rfl
    rw [eF,eE]
    exact cross G₁ G₂ n₁ n₂ (readsSet_mid e c) he.feas_mid hm₁.le hm₂.le hc₁ hc₂
  refine ⟨hmid,marginal_norm E F hs b hb ((inv_pos.mpr (mul_pos hm₁ hm₂)).trans_le hmid.1)
    (one_le_mul_of_one_le_of_one_le hr₁ hr₂) ?_⟩
  have eF : gamOf F = (graphLaw G₁ n₁).map (fun y (i : Fin 2) => rowRead e c y i.castSucc) := by
    rw [gamOf,lawF,map_map']; rfl
  have eE : gamOf E = (graphLaw G₂ n₂).map (fun y (i : Fin 2) => rowRead e c y i.castSucc) := by
    rw [gamOf,lawE,map_map']; rfl
  rw [eF,eE]
  intro x y
  exact cross G₁ G₂ n₁ n₂ (readsSet_low e c) he.feas_low (zero_le_one.trans hr₁)
    (zero_le_one.trans hr₂) hc₃ hc₄ ![x,b] ![y,b]

private theorem rate_one (q : ℝ) (hq : 0 ≤ q) (a b mid : Bool) : 1 ≤ rate q a b mid := by
  have l : 1 ≤ low q := by unfold low; linarith [show 0 ≤ 40/q by positivity]
  have h : 1 ≤ high q := by unfold high; linarith [show 0 ≤ 5/√q by positivity]
  unfold rate
  exact one_le_mul_of_one_le_of_one_le (by split <;> first | exact h | exact le_rfl) (one_le_pow₀ l)

def fieldTy (b : Bool) : FieldTy := if b then .F else .E

private theorem physical (b : Bool) (p : ℕ) [Fact p.Prime] (hp : 10^8 ≤ p)
    (w : WeilBound (ZMod p)) (h20 : (2:ℝ)^20 ≤ p) (hn : TailNonempty p) :
    let E := rowLaw1 (tailFieldLaws p hn) .E rfl (fieldTy b)
    let F := rowLaw1 (tailFieldLaws p hn) .F rfl (fieldTy b)
    let m := rate p true b true * rate p false b true
    let r := rate p true b false * rate p false b false
    ∀ ξ, (nuOf E).weight ξ ≠ 0 → (m⁻¹ ≤ midDens E F ξ ∧ midDens E F ξ ≤ m) ∧
      nrm (nubOf E ξ) (fun x => kone (nubOf E ξ) (foldUnit E F ξ) x-1) ≤ r-1 := by
  intro E F m r ξ hξ
  have h (a c : Bool) := rate_one p (Nat.cast_nonneg p) a b c
  cases b
  · exact frame (fieldGraph .F .E (Fin 1)) (fieldGraph .E .E (Fin 1))
      (hn.one .F .E) (hn.one .E .E) (Equiv.refl _) (cOne .E) (frameEdges_row0 .E (Fin 1))
      E F (one0E_eq p hn .E) (one0F_eq p hn .E) ((tail_upperDatumHyp p w h20 hn).one0 .E).supp
      (zero_lt_one.trans_le (h true true)) (zero_lt_one.trans_le (h false true))
      (h true false) (h false false) (completion hp w true false true) (completion hp w false false true)
      (completion hp w true false false) (completion hp w false false false) ξ hξ
  · exact frame (fieldGraph .F .F (Fin 1)) (fieldGraph .E .F (Fin 1))
      (hn.one .F .F) (hn.one .E .F) (Equiv.refl _) (cOne .F) (frameEdges_row0 .F (Fin 1))
      E F (one0E_eq p hn .F) (one0F_eq p hn .F) ((tail_upperDatumHyp p w h20 hn).one0 .F).supp
      (zero_lt_one.trans_le (h true true)) (zero_lt_one.trans_le (h false true))
      (h true false) (h false false) (completion hp w true true true) (completion hp w false true true)
      (completion hp w true true false) (completion hp w false true false) ξ hξ

private theorem scalar {q : ℝ} (hq : 10^8 ≤ q) (b : Bool) :
    rate q true b true * rate q false b true ≤ 1+960/q ∧
    rate q true b false * rate q false b false-1 ≤ (51/10)/√q := by
  have hq₀ : 0 < q := by linarith
  have hs : (10000:ℝ) ≤ √q := (Real.le_sqrt (by norm_num) hq₀.le).mpr (by linarith)
  have hs₀ : 0 < √q := by linarith
  have hs₂ := Real.sq_sqrt hq₀.le
  have hε : 0 ≤ 40/q := by positivity
  have power (n : ℕ) (hn : n ≤ 12) : low q ^ n ≤ 1+2*n*(40/q) := by
    apply one_add_pow_le hε
    have h : (n:ℝ) ≤ 12 := by exact_mod_cast hn
    rw [←mul_div_assoc,div_le_iff₀ hq₀]; linarith
  have h₁ : low q ^ 12 ≤ 1+960/q := by convert power 12 (by decide) using 1; ring
  have h₂ : low q ^ 6 ≤ 1+480/q := by convert power 6 (by decide) using 1; ring
  constructor
  · simpa [rate,heavy,←pow_add] using h₁
  · have hl := pow_nonneg (show 0 ≤ low q by unfold low; positivity) 6
    have h : 1 ≤ high q := by unfold high; linarith [show 0 ≤ 5/√q by positivity]
    have hh : high q*(1+480/q)-1 ≤ (51/10)/√q := by
      unfold high
      field_simp [hq₀.ne',hs₀.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ √q by positivity)]
    apply le_trans _ hh
    apply sub_le_sub_right _ 1
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans h))
    cases b
    · simpa [rate,heavy,←pow_add] using (le_mul_of_one_le_left hl h)
    · simp [rate,heavy,mul_assoc,←pow_add]

private theorem prices : ∀ k : Fin 310,
    10^8 ≤ (bandOf k).1 ∧ (960:ℚ) ≤ (bandOf k).1*((JointRows.entry k).prices false .F).ell ∧
    0 ≤ ((JointRows.entry k).prices false .F).ell ∧
    51/10 ≤ ((JointRows.entry k).prices false .F).marginal ∧
    51/10 ≤ ((JointRows.entry k).prices false .E).marginal := by decide +kernel

theorem reserved_marginal (b : Bool) (k : Fin 310) (p : ℕ) [Fact p.Prime] (hp : (bandOf k).1 ≤ p)
    (w : WeilBound (ZMod p)) (h20 : (2:ℝ)^20 ≤ p) (hn : TailNonempty p) :
    let E := rowLaw1 (tailFieldLaws p hn) .E rfl (fieldTy b)
    let F := rowLaw1 (tailFieldLaws p hn) .F rfl (fieldTy b)
    let v := (JointRows.entry k).prices false (toFType (fieldTy b))
    ∀ ξ, (nuOf E).weight ξ ≠ 0 → nrm (nubOf E ξ)
      (fun x => kone (nubOf E ξ) (foldUnit E F ξ) x-1) ≤ (v.marginal:ℝ)*(√(p:ℝ))⁻¹ := by
  intro E F v ξ hξ
  obtain ⟨hl,_,_,hf,he⟩ := prices k
  have hq := hl.trans hp
  have h := (physical b p hq w h20 hn ξ hξ).2.trans (scalar (by exact_mod_cast hq) b).2
  have hc : (51/10:ℚ) ≤ v.marginal := by cases b <;> first | exact he | exact hf
  have hR := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hR
  rw [div_eq_mul_inv] at h
  exact h.trans (mul_le_mul_of_nonneg_right hR (by positivity))

theorem reserved_fold_middle (k : Fin 310) (p : ℕ) [Fact p.Prime] (hp : (bandOf k).1 ≤ p)
    (w : WeilBound (ZMod p)) (h20 : (2:ℝ)^20 ≤ p) (hn : TailNonempty p) :
    let E := rowLaw1 (tailFieldLaws p hn) .E rfl .F
    let F := rowLaw1 (tailFieldLaws p hn) .F rfl .F
    let ell : ℝ := ((JointRows.entry k).prices false .F).ell
    ∀ ξ, (nuOf E).weight ξ ≠ 0 → Real.exp (-ell) ≤ midDens E F ξ ∧ midDens E F ξ ≤ Real.exp ell := by
  intro E F ell ξ hξ
  obtain ⟨hl,hp₁,hn₁,_,_⟩ := prices k
  have hq := hl.trans hp
  have hpos : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hR := (Rat.cast_le (K:=ℝ)).mpr hp₁
  push_cast at hR
  have hℓ : 960/(p:ℝ) ≤ ell := by
    rw [div_le_iff₀ hpos,mul_comm]
    exact hR.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by exact_mod_cast hn₁))
  have hbound : rate p true true true * rate p false true true ≤ Real.exp ell := calc
    _ ≤ 1+960/(p:ℝ) := (scalar (q := p) (by exact_mod_cast hq) true).1
    _ ≤ 1+ell := by linarith only [hℓ]
    _ ≤ Real.exp ell := by linarith only [Real.add_one_le_exp ell]
  obtain ⟨⟨lo,hi⟩,_⟩ := physical true p hq w h20 hn ξ hξ
  refine ⟨?_,hi.trans hbound⟩
  rw [Real.exp_neg]
  exact (inv_anti₀ (mul_pos (zero_lt_one.trans_le (rate_one p hpos.le _ _ _))
    (zero_lt_one.trans_le (rate_one p hpos.le _ _ _))) hbound).trans lo

end Sarkozy.RecordInduction.UpperPrime.RowCounts.Reserved
