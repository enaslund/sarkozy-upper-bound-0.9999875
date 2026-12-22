module

public import Sarkozy.UpperCapsPaper.StarPivotSupports

/-! # The packed pivot calculation on the two physical cuts -/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

open Finset Sarkozy.SpectralD.Root Sarkozy.SecondOrder

/-- The paper numbers the chamber half by its slot code and the layer half by half its slot code. -/
def LL20_vertex (n : Nat) : LL20.cut.Half :=
  ⟨slotOfCode (n % 36), (show ∀ i : Fin 36, slotOfCode i.val ∈ LL20.cut.half by decide +kernel)
    ⟨n%36, Nat.mod_lt _ (by decide)⟩⟩

def LL22_vertex (n : Nat) : LL22.cut.Half :=
  ⟨slotOfCode (2 * (n % 36)), (show ∀ i : Fin 36, slotOfCode (2*i.val) ∈ LL22.cut.half by decide +kernel)
    ⟨n%36, Nat.mod_lt _ (by decide)⟩⟩

/-- Finite checks aligning the prefix of each printed order with the set of all
physical vertices strictly earlier in the corresponding linear order. -/
def prefixesAgree {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V] (table : List (List Int))
    (order : List Nat) (vertex : Nat → V) (mask : V → Signs) : Prop :=
  let rows := order.map (fun n => (table.map rowSigns).getD n ⟨0,0⟩)
  ∀ k : Fin 36,
    let v := vertex (order.getD k.val 0)
    let xs := ((order.take k.val).map vertex).reverse
    xs.Nodup ∧ xs.toFinset = univ.filter (· < v) ∧
      xs.map mask = (rows.take k.val).reverse ∧ mask v = rows.getD k.val ⟨0,0⟩

instance {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V] (t : List (List Int)) (o : List Nat)
    (v : Nat → V) (m : V → Signs) : Decidable (prefixesAgree t o v m) := by
  unfold prefixesAgree
  infer_instance

theorem LL20_norm_prefixes : letI := LL20_normLinear
    prefixesAgree LL20_sigTable LL20_normOrder LL20_vertex LL20_mask := by decide +kernel

theorem LL20_mean_prefixes : letI := LL20_meanLinear
    prefixesAgree LL20_sigTable (meanOrder LL20_sigTable) LL20_vertex LL20_mask := by decide +kernel

theorem LL22_norm_prefixes : letI := LL22_normLinear
    prefixesAgree LL22_sigTable LL22_normOrder LL22_vertex LL22_mask := by decide +kernel

theorem LL22_mean_prefixes : letI := LL22_meanLinear
    prefixesAgree LL22_sigTable (meanOrder LL22_sigTable) LL22_vertex LL22_mask := by decide +kernel

/-- With the verified prefixes, the exact integer group at each position equals
the six physical moments of the analytic proof for that vertex. -/
theorem physical_group_at {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V] (table : List (List Int))
    (order : List Nat) (vertex : Nat → V) (mask : V → Signs) (c : Finset V → ℝ)
    (hp : prefixesAgree table order vertex mask)
    (hc : ∀ i (T : Finset V), i ∉ T → (supportCoeff mask (mask i) T : ℝ) = c (insert i T))
    (k : Fin 36) :
    let v := vertex (order.getD k.val 0)
    (pivotGroupAt table order k.val).agreesWith
      (fun T : pivotGroup supports3 v => c T.val) (fun T => T.val.card - 1) := by
  dsimp only
  obtain ⟨hn,he,hm,hv⟩ := hp k
  have h := pivot_group_agrees (vertex (order.getD k.val 0)) _ hn he mask c (hc _)
  rwa [hm,hv] at h


/-- The row attached to a physical vertex by the position of its printed code. -/
def vertexRow {V : Type*} (code : V → Nat) (order : List Nat) (rows : List Row) (v : V) : Row :=
  rows.getD (order.idxOf (code v)) ⟨0,Group.zero,0,0⟩

def correctRanks {V : Type*} [Fintype V] [DecidableEq V] (code : V → Nat)
    (order : List Nat) (vertex : Nat → V) : Prop :=
  ∀ v, let k := order.idxOf (code v)
       k < 36 ∧ vertex (order.getD k 0) = v ∧ order.getD k 0 = code v

instance {V : Type*} [Fintype V] [DecidableEq V] (c : V → Nat) (o : List Nat) (v : Nat → V) :
    Decidable (correctRanks c o v) := by unfold correctRanks; infer_instance

theorem group_at_vertex {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V] (table : List (List Int))
    (order : List Nat) (rows : List Row) (vertex : Nat → V) (code : V → Nat)
    (mask : V → Signs) (c : Finset V → ℝ)
    (hp : prefixesAgree table order vertex mask) (hr : correctRanks code order vertex)
    (hw : rowsAgree table order rows)
    (hc : ∀ i (T : Finset V), i ∉ T → (supportCoeff mask (mask i) T : ℝ) = c (insert i T))
    (v : V) :
    let w := vertexRow code order rows v
    w.degree = degree table (code v) ∧ w.group.agreesWith
      (fun T : pivotGroup supports3 v => c T.val) (fun T => T.val.card - 1) := by
  obtain ⟨hk,hv,hcode⟩ := hr v
  let k : Fin 36 := ⟨order.idxOf (code v),hk⟩
  obtain ⟨hd, hg⟩ := hw.2 k
  have h := physical_group_at table order vertex mask c hp hc k
  dsimp only at h ⊢
  have hvertex : vertex (order.getD k.val 0) = v := hv
  rw [hvertex] at h
  exact ⟨hd.trans (congrArg (degree table) hcode),hg ▸ h⟩

private theorem row_moments_le {ι : Type*} [Fintype ι] (w : Row) (r e : ℝ)
    (b : ι → ℝ) (s : ι → Nat) (hs : ∀ t, 1 ≤ s t) (h : w.group.agreesWith b s)
    (hd : w.degree % 2 = 0) (hg : good w) (hr : 0 ≤ r) (ht : r ≤ (rHi : ℝ))
    (he : e ≤ w.α*r + (w.β : ℝ)/firstBand) :
    pivD2 r w.degree e b s ≤ (w.D : ℝ)^2 ∧ pivK r w.degree 36 e b s ≤ (w.K : ℝ) := by
  let ε := w.α*r + (w.β : ℝ)/firstBand
  have hden : 0 < 1-ε := by
    have hh : 0 < w.den (rHi : ℝ) := by simpa [Row.den] using ((Rat.cast_lt (K := ℝ)).2 hg.1)
    exact hh.trans_le (show w.den (rHi : ℝ) ≤ w.den r by unfold Row.den; gcongr)
  have hle : 1-ε ≤ 1-e := sub_le_sub_left he _
  have hm := row_moments w r b s h hd
  obtain ⟨_, hD, _, hK⟩ := good_sound w hg hr ht
  constructor
  · apply le_trans _ (hm.1.le.trans hD)
    exact div_le_div_of_nonneg_left (add_nonneg (pivA_nonneg b)
      (mul_nonneg hr (pivE_nonneg hr _ _ hs))) hden hle
  · apply le_trans _ (hm.2.le.trans hK)
    unfold pivK
    apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hden hle)
    have hU := pivU_nonneg b s
    have hV := pivV_nonneg b hs
    have hW := pivW_nonneg b s
    have hX := pivX_nonneg b s
    have hd0 : (0 : ℝ) ≤ w.degree := Nat.cast_nonneg _
    have hcoeff : 0 ≤ (w.degree : ℝ)/2 + (36:Nat) - 1 := by norm_num; linarith
    positivity

def physicalSquared {V : Type*} [Fintype V] [LinearOrder V] (w : V → Row) : ℚ :=
  (∑ i, (w i).D ^ 2) + 2*rHi*∑ i, (w i).K * ∑ j ∈ univ.filter (· < i), (w j).D

def physicalMean {V : Type*} [Fintype V] (w : V → Row) : ℚ := 36 + ∑ i, (w i).K

open Sarkozy.Spectral

/-- The concrete per-vertex pivot inequalities imply the analytic star envelopes
for the actual graph law. The two applications below choose the order separately. -/
theorem graph_star_caps {p : Nat} [Fact p.Prime] (D : Cuts.SpecData Slot) [LinearOrder D.cut.Half]
    (hW : Labellings.WeilBound (ZMod p)) (hne : (Labellings.injLabellings (ZMod p) D.halfGraph).Nonempty)
    (he : ∀ v, graphCountError (p := p) D.halfGraph v < 1)
    (hp : firstBand ≤ p) (w : D.cut.Half → Row) (hn : Fintype.card D.cut.Half = 36)
    (hdeg : ∀ v, (graphNbrs D.halfGraph v).card = (w v).degree)
    (hw : ∀ v, good (w v) ∧ ((w v).degree = 8 ∨ (w v).degree = 10))
    (hgrp : ∀ v, (w v).group.agreesWith
      (fun T : pivotGroup supports3 v => starCoeff D.Nset (starCoef (p := p) D) T.val)
      (fun T => T.val.card - 1))
    (heven : starBEven D.Nset (starCoef (p := p) D) = -36) :
    let L := graphPinned hW D.halfGraph hne he
    starMstar L D.Nset (starCoef (p := p) D) ≤ 1 / Real.sqrt p * Real.sqrt (physicalSquared w) ∧
    starZstar L D.Nset (starCoef (p := p) D) ≤ (1 / Real.sqrt p)^2 * (physicalMean w : ℝ) := by
  let r := 1 / Real.sqrt p
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hx : (0 : ℝ) < firstBand := by norm_num [firstBand]
  have hrH : r ≤ (rHi : ℝ) := (one_div_le_one_div_of_le (Real.sqrt_pos.2 hx)
    (Real.sqrt_le_sqrt (by exact_mod_cast hp))).trans firstBand_r_le
  let L := graphPinned hW D.halfGraph hne he
  let b := starCoeff D.Nset (starCoef (p := p) D)
  let m (i : D.cut.Half) := pivotD2 L supports3 b i
  let k (i : D.cut.Half) := pivotK L supports3 b i
  have hmk (v : D.cut.Half) : m v ≤ ((w v).D : ℝ)^2 ∧ k v ≤ ((w v).K : ℝ) := by
    have hs (T : pivotGroup supports3 v) : 1 ≤ T.val.card-1 := by
      have ht := supports3_card (mem_pivotGroup.mp T.2).1
      omega
    obtain ⟨hg, hd⟩ := hw v
    have ha := row_moments_le (w v) r (graphCountError (p := p) D.halfGraph v)
      _ _ hs (hgrp v) (by rcases hd with h | h <;> simp [h]) hg hr hrH
      (graphCountError_row D.halfGraph v _ hn (hdeg v) hd hp)
    change pivD2 r (graphNbrs D.halfGraph v).card _ _ _ ≤ _ ∧
      pivK r (graphNbrs D.halfGraph v).card (Fintype.card D.cut.Half) _ _ _ ≤ _
    rwa [hdeg v, hn]
  have hD0 (v : D.cut.Half) : (0 : ℝ) ≤ (w v).D := by unfold Row.D; positivity
  have hK0 (v : D.cut.Half) : (0 : ℝ) ≤ (w v).K := by unfold Row.K; positivity
  have hS (v : D.cut.Half) : Real.sqrt (m v) ≤ ((w v).D : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hD0 v,(hmk v).1⟩
  have hprev (v : D.cut.Half) : ∑ j ∈ univ.filter (· < v), Real.sqrt (m j) ≤
      ∑ j ∈ univ.filter (· < v), ((w j).D : ℝ) := sum_le_sum (fun j _ => hS j)
  have hbase : (∑ i, m i) + 2*r*∑ i, k i * ∑ j ∈ univ.filter (· < i), Real.sqrt (m j)
      ≤ (physicalSquared w : ℝ) := by
    unfold physicalSquared
    push_cast
    apply add_le_add (sum_le_sum (fun i _ => (hmk i).1))
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
      mul_le_mul (hmk i).2 (hprev i) (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (hK0 i)))
      (by positivity : 0 ≤ 2*r)).trans ?_
    exact mul_le_mul_of_nonneg_right (by gcongr) (sum_nonneg fun _ _ =>
      mul_nonneg (hK0 _) (sum_nonneg fun _ _ => hD0 _))
  constructor
  · change Real.sqrt (r^2 * _) ≤ r * Real.sqrt _
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbase) hr
  · change r^2 * ((∑ i, k i) + |starBEven D.Nset (starCoef D)|) ≤ r^2 * (physicalMean w : ℝ)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
    rw [heven, show |(-36 : ℝ)| = 36 by norm_num, add_comm]
    unfold physicalMean
    push_cast
    exact add_le_add_right (sum_le_sum fun i _ => (hmk i).2) 36

set_option maxHeartbeats 1500000 in
/-- The analytic star norm estimate with the LL20 norm permutation. -/
theorem LL20_norm_physical {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Labellings.WeilBound (ZMod p)) (hne : (Labellings.injLabellings (ZMod p) LL20.halfGraph).Nonempty)
    (he : ∀ i, graphCountError (p := p) LL20.halfGraph i < 1)
    (hw : rowsAgree LL20_sigTable LL20_normOrder LL20_normRows) :
    letI := LL20_normLinear
    starMstar (graphPinned hW LL20.halfGraph hne he) LL20.Nset (starCoef (p := p) LL20) ≤
      (1 / Real.sqrt p) * (312682963 / 100000) := by
  let _ := LL20_normLinear
  let code := (fun (v : LL20.cut.Half) => slotCode v.1)
  let w := vertexRow code LL20_normOrder LL20_normRows
  have hg := group_at_vertex LL20_sigTable LL20_normOrder LL20_normRows
    LL20_vertex code LL20_mask (starCoeff LL20.Nset (starCoef (p := p) LL20)) LL20_norm_prefixes (by decide +kernel) hw
    (LL20_supportCoeff hp3)
  have h := graph_star_caps LL20 hW hne he hp w LL20_card_half
    (fun v => (LL20_degree v).trans (hg v).1.symm) (by decide +kernel)
    (fun v => (hg v).2) (LL20_starBEven hp3)
  have hval : physicalSquared w ≤ (312682963 / 100000:ℚ)^2 := by decide +kernel
  have hM : Real.sqrt (physicalSquared w : ℝ) ≤ (312682963 / 100000:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using ((Rat.cast_le (K := ℝ)).2 hval)⟩
  exact h.1.trans (mul_le_mul_of_nonneg_left hM (by positivity))


set_option maxHeartbeats 1500000 in
/-- The analytic star mean estimate with the LL20 mean permutation. -/
theorem LL20_mean_physical {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Labellings.WeilBound (ZMod p)) (hne : (Labellings.injLabellings (ZMod p) LL20.halfGraph).Nonempty)
    (he : ∀ i, graphCountError (p := p) LL20.halfGraph i < 1)
    (hw : rowsAgree LL20_sigTable (meanOrder LL20_sigTable) LL20_meanRows) :
    letI := LL20_meanLinear
    starZstar (graphPinned hW LL20.halfGraph hne he) LL20.Nset (starCoef (p := p) LL20) ≤
      (1 / Real.sqrt p)^2 * 2359270230 := by
  let _ := LL20_meanLinear
  let code := (fun (v : LL20.cut.Half) => slotCode v.1)
  let w := vertexRow code (meanOrder LL20_sigTable) LL20_meanRows
  have hg := group_at_vertex LL20_sigTable (meanOrder LL20_sigTable) LL20_meanRows
    LL20_vertex code LL20_mask (starCoeff LL20.Nset (starCoef (p := p) LL20)) LL20_mean_prefixes (by decide +kernel) hw
    (LL20_supportCoeff hp3)
  have h := graph_star_caps LL20 hW hne he hp w LL20_card_half
    (fun v => (LL20_degree v).trans (hg v).1.symm) (by decide +kernel)
    (fun v => (hg v).2) (LL20_starBEven hp3)
  have hval : physicalMean w ≤ (2359270230:ℚ) := by decide +kernel
  exact h.2.trans (mul_le_mul_of_nonneg_left (by simpa using ((Rat.cast_le (K := ℝ)).2 hval)) (sq_nonneg _))


set_option maxHeartbeats 1500000 in
/-- The analytic star norm estimate with the LL22 norm permutation. -/
theorem LL22_norm_physical {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Labellings.WeilBound (ZMod p)) (hne : (Labellings.injLabellings (ZMod p) LL22.halfGraph).Nonempty)
    (he : ∀ i, graphCountError (p := p) LL22.halfGraph i < 1)
    (hw : rowsAgree LL22_sigTable LL22_normOrder LL22_normRows) :
    letI := LL22_normLinear
    starMstar (graphPinned hW LL22.halfGraph hne he) LL22.Nset (starCoef (p := p) LL22) ≤
      (1 / Real.sqrt p) * (118422565 / 100000) := by
  let _ := LL22_normLinear
  let code := (fun (v : LL22.cut.Half) => slotCode v.1 / 2)
  let w := vertexRow code LL22_normOrder LL22_normRows
  have hg := group_at_vertex LL22_sigTable LL22_normOrder LL22_normRows
    LL22_vertex code LL22_mask (starCoeff LL22.Nset (starCoef (p := p) LL22)) LL22_norm_prefixes (by decide +kernel) hw
    (LL22_supportCoeff hp3)
  have h := graph_star_caps LL22 hW hne he hp w LL22_card_half
    (fun v => (LL22_degree v).trans (hg v).1.symm) (by decide +kernel)
    (fun v => (hg v).2) (LL22_starBEven hp3)
  have hval : physicalSquared w ≤ (118422565 / 100000:ℚ)^2 := by decide +kernel
  have hM : Real.sqrt (physicalSquared w : ℝ) ≤ (118422565 / 100000:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using ((Rat.cast_le (K := ℝ)).2 hval)⟩
  exact h.1.trans (mul_le_mul_of_nonneg_left hM (by positivity))


set_option maxHeartbeats 1500000 in
/-- The analytic star mean estimate with the LL22 mean permutation. -/
theorem LL22_mean_physical {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Labellings.WeilBound (ZMod p)) (hne : (Labellings.injLabellings (ZMod p) LL22.halfGraph).Nonempty)
    (he : ∀ i, graphCountError (p := p) LL22.halfGraph i < 1)
    (hw : rowsAgree LL22_sigTable (meanOrder LL22_sigTable) LL22_meanRows) :
    letI := LL22_meanLinear
    starZstar (graphPinned hW LL22.halfGraph hne he) LL22.Nset (starCoef (p := p) LL22) ≤
      (1 / Real.sqrt p)^2 * 1058941073 := by
  let _ := LL22_meanLinear
  let code := (fun (v : LL22.cut.Half) => slotCode v.1 / 2)
  let w := vertexRow code (meanOrder LL22_sigTable) LL22_meanRows
  have hg := group_at_vertex LL22_sigTable (meanOrder LL22_sigTable) LL22_meanRows
    LL22_vertex code LL22_mask (starCoeff LL22.Nset (starCoef (p := p) LL22)) LL22_mean_prefixes (by decide +kernel) hw
    (LL22_supportCoeff hp3)
  have h := graph_star_caps LL22 hW hne he hp w LL22_card_half
    (fun v => (LL22_degree v).trans (hg v).1.symm) (by decide +kernel)
    (fun v => (hg v).2) (LL22_starBEven hp3)
  have hval : physicalMean w ≤ (1058941073:ℚ) := by decide +kernel
  exact h.2.trans (mul_le_mul_of_nonneg_left (by simpa using ((Rat.cast_le (K := ℝ)).2 hval)) (sq_nonneg _))

end Sarkozy.UpperCapsPaper.StarPivot
