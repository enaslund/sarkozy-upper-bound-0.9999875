module

public import Supplement.SelectedMiddleRootTiltComponents

/-! Uniform and pinned component rows for the unweighted collision terms of
the selected six-cycle resummation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles

open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap
variable {p : ℕ} [Fact p.Prime]

theorem column_le_four (x : Config (ZMod p)) (j : Fin 3) (z : ZMod p) : column x j z ≤ 4 := by
  have h₁ := abs_le.mp (abs_chi_le_one (z-x (j+2)))
  have h₂ := abs_le.mp (abs_chi_le_one (z-x (j+1)))
  calc column x j z ≤ (2:ℝ)*2 := mul_le_mul (by linarith only [h₁.2]) (by linarith only [h₂.1])
         (by linarith only [h₂.2]) (by norm_num)
       _ = _ := by norm_num

theorem phi_le_64 (x y : Config (ZMod p)) : phi x y ≤ 64 := by
  calc phi x y ≤ ∏ _ : Fin 3,(4:ℝ)  := prod_le_prod₀ (fun j _ => column_nonneg x j (y j)) (fun j _ => column_le_four x j (y j))
       _ = _ := by norm_num

noncomputable def pinned (x : Config (ZMod p)) (j : Fin 3) (z : ZMod p) (y : Config (ZMod p)) : ℝ :=
  if y j=z then phi x y else 0

private theorem pin_nonneg (x : Config (ZMod p)) (j : Fin 3) (z : ZMod p) (y : Config (ZMod p)) :
    0 ≤ pinned x j z y := by unfold pinned; split <;> first | exact phi_nonneg _ _ | rfl

theorem pinned_sum (hp2 : p≠2) (x : Config (ZMod p)) (hx : Function.Injective x) (j : Fin 3) (z : ZMod p) :
    ∑ y,pinned x j z y = column x j z*((p:ℝ)+1)^2 := by
  let T (i : Fin 3) (t : ZMod p) := if i=j ∧ t≠z then 0 else column x i t
  have ef (y : Config (ZMod p)) : pinned x j z y = ∏ i,T i (y i) := by
    by_cases e : y j=z
    · rw [pinned,ite_eq_left e]
      exact prod_congr rfl fun i _ => (ite_eq_right (fun h => h.2 (h.1 ▸ e))).symm
    · rw [pinned,ite_eq_right e]
      exact (prod_eq_zero (f:=fun i => T i (y i)) (mem_univ j) (ite_eq_left ⟨rfl,e⟩)).symm
  have part (i : Fin 3) : ∑ t,T i t = if i=j then column x j z else (p:ℝ)+1 := by
    by_cases e : i=j
    · subst i; simp [T]
    · simp only [T,e,false_and,↓reduceIte,column_sum hp2 x hx]
  rw [sum_congr rfl (fun y _ => ef y),← Fintype.prod_sum,prod_congr rfl (fun i _ => part i)]
  fin_cases j <;> simp [Fin.prod_univ_three] <;> ring

/-- Every value of one input coordinate has the same bound for its weighted
mass, uniformly in the injective output triangle. -/
theorem phi_row_pinned (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (x : Config (ZMod p)) (hx : Function.Injective x) (j : Fin 3) (z : ZMod p) :
    let q := 1/(p:ℝ)
    (graphLaw triangle hn).expect (pinned x j z) ≤ 4*Layer.dMu q*(1+q)^2*q := by
  let S := injLabellings (ZMod p) triangle
  have hS : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  dsimp only
  rw [Cuts.SpecData.graphLaw_expect']
  have hs := sum_le_sum_of_subset_of_nonneg (show S⊆univ from subset_univ _) (fun y _ _ => pin_nonneg x j z y)
  rw [pinned_sum (by omega) x hx j z] at hs
  apply (div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right (column_le_four x j z) (sq_nonneg _))) hS.le).trans
  have hc := triangle_card h3
  change 8*(S.card:ℝ)=_ at hc
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hne : (p:ℝ)^2-1≠0 := by nlinarith only [hp1,mul_pos (sub_pos.mpr hp1) (by linarith only [hp0] : 0<(p:ℝ)+1)]
  have hden : 1-(1/(p:ℝ))^2 ≠ 0 := by
    field_simp [hp0.ne']; exact div_ne_zero hne (pow_ne_zero _ hp0.ne')
  apply le_of_eq
  rw [show (S.card:ℝ)=(p:ℝ)*(p-1)*(p+1)/8 by linarith only [hc]]
  have hplus : (p:ℝ)+1≠0 := by linarith only [hp0]
  unfold Layer.dMu
  field_simp [hp0.ne',hden,hne,sub_ne_zero.mpr hp1.ne',hplus]
  ring

/-- The separate twin-pin estimate uses only coordinate uniformity and the
pointwise ceiling for the single six-cycle. -/
theorem phi_row_twin (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (x : Config (ZMod p)) (j : Fin 3) (z : ZMod p) :
    (graphLaw triangle hn).expect (pinned x j z) ≤ 64/(p:ℝ) := by
  let μ := graphLaw triangle hn
  have hu := graphLaw_vertex_uniform triangle hn j (fun t => if t=z then (64:ℝ) else 0)
  rw [FiniteLaw.expect_uniform] at hu
  simp only [sum_ite_eq',mem_univ,↓reduceIte,ZMod.card] at hu
  exact (μ.expect_mono fun y => by
    change (if y j=z then phi x y else 0) ≤ if y j=z then 64 else 0
    split <;> first | exact phi_le_64 _ _ | rfl).trans hu.le

/-- The full product law charges a pin in the first component by exactly the
product of the corresponding component expectations. -/
theorem soft_pinned_left (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (j : Fin 3) (z : ZMod p) :
    let a := (charts x).1; let b := (charts x).2; let t := graphLaw triangle (triangle_nonempty hn)
    (softLaw hn).expect (fun y => pinned a j z (charts y).1*phi b (charts y).2) =
      t.expect (pinned a j z)*t.expect (phi b) := by
  let t := graphLaw triangle (triangle_nonempty hn)
  let g (v : Config (ZMod p)×Config (ZMod p)) := pinned (charts x).1 j z v.1*phi (charts x).2 v.2
  change (softLaw hn).expect (g ∘ charts) = _
  rw [soft_expect,FiniteLaw.expect_product]
  simp only [g,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const]

theorem soft_pinned_right (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (j : Fin 3) (z : ZMod p) :
    let a := (charts x).1; let b := (charts x).2; let t := graphLaw triangle (triangle_nonempty hn)
    (softLaw hn).expect (fun y => phi a (charts y).1*pinned b j z (charts y).2) =
      t.expect (phi a)*t.expect (pinned b j z) := by
  let g (v : Config (ZMod p)×Config (ZMod p)) := phi (charts x).1 v.1*pinned (charts x).2 j z v.2
  change (softLaw hn).expect (g ∘ charts) = _
  rw [soft_expect,FiniteLaw.expect_product]
  simp only [g,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const]

/-- Pinning one input label of the physical twelve-edge product, in either
triangle. The two bounds are the cross-component and twin prices of (L4). -/
theorem soft_pin_prices (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (hx : good x) (side : Bool) (j : Fin 3) (z : ZMod p) :
    let q := 1/(p:ℝ)
    let mass := (softLaw hn).expect (fun y => if (if side then (charts y).1 else (charts y).2) j=z
      then SpectralD.Cx.prodKer L21.cut x y else 0)
    mass ≤ 4*Layer.dMu q^2*(1+q)^5*q ∧ mass ≤ 64*Layer.MPhi q*q := by
  let t := graphLaw triangle (triangle_nonempty hn)
  let q := 1/(p:ℝ)
  have phys := (mem_half x).1 hx
  have inj {a : Config (ZMod p)} (ha : a ∈ injLabellings (ZMod p) triangle) : Function.Injective a :=
    fun i j e => ((mem_injLabellings_iff_feasible _ _).1 ha).1 i (mem_univ _) j (mem_univ _) e
  have priced (a b : Config (ZMod p)) (ha : Function.Injective a) (hb : Function.Injective b) :
      t.expect (pinned a j z)*t.expect (phi b) ≤ 4*Layer.dMu q^2*(1+q)^5*q ∧
      t.expect (pinned a j z)*t.expect (phi b) ≤ 64*Layer.MPhi q*q := by
    have hφ := phi_row h3 (triangle_nonempty hn) b hb
    have hpos := t.expect_nonneg (phi_nonneg b)
    have hpn := phi_row_pinned h3 (triangle_nonempty hn) a ha j z
    have hxpn : 0≤4*Layer.dMu q*(1+q)^2*q := (t.expect_nonneg (pin_nonneg a j z)).trans hpn
    refine ⟨(mul_le_mul hpn hφ hpos hxpn).trans_eq ?_,
      (mul_le_mul (phi_row_twin (triangle_nonempty hn) a j z) hφ hpos (by positivity)).trans_eq ?_⟩
    · change 4*Layer.dMu q*(1+q)^2*q*Layer.MPhi q=_
      unfold Layer.MPhi; ring
    · dsimp only [q]; ring
  dsimp only
  cases side
  · have ef (y : Chart (ZMod p)) : (if (charts y).2 j=z then SpectralD.Cx.prodKer L21.cut x y else 0) =
        phi (charts x).1 (charts y).1*pinned (charts x).2 j z (charts y).2 := by
      rw [product_components h3]; unfold pinned; split <;> simp
    simp only [Bool.false_eq_true,↓reduceIte,ef,soft_pinned_right]
    have h := priced _ _ (inj phys.2.1) (inj phys.1)
    rw [mul_comm (t.expect (pinned (charts x).2 j z))] at h
    exact h
  · have ef (y : Chart (ZMod p)) : (if (charts y).1 j=z then SpectralD.Cx.prodKer L21.cut x y else 0) =
        pinned (charts x).1 j z (charts y).1*phi (charts x).2 (charts y).2 := by
      rw [product_components h3]; unfold pinned; split <;> simp
    simp only [↓reduceIte,ef,soft_pinned_left]
    exact priced _ _ (inj phys.1) (inj phys.2.1)

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
