module

public import Supplement.SelectedMiddleRootTiltExpansion

/-! The complete selected-coincidence price for one averaged square, including
both orientations of the large equal-pair score and single-label collisions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap
variable {p : ℕ} [Fact p.Prime]

private theorem soft_two (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (i j : Fin 3) (g : ZMod p → ZMod p → ℝ) :
    (softLaw hn).expect (fun x => g (x (even i)) (x (odd j))) =
      (FiniteLaw.uniform (ZMod p)).expect (fun a => (FiniteLaw.uniform (ZMod p)).expect (g a)) := by
  let μ := graphLaw triangle (triangle_nonempty hn)
  let G (v : Config (ZMod p) × Config (ZMod p)) := g (v.1 i) (v.2 j)
  change (softLaw hn).expect (G ∘ charts) = _
  rw [soft_expect,FiniteLaw.expect_product]
  have h (x : Config (ZMod p)) : μ.expect (fun y => G (x,y))=(FiniteLaw.uniform (ZMod p)).expect (g (x i)) :=
    graphLaw_vertex_uniform triangle (triangle_nonempty hn) j (g (x i))
  change μ.expect (fun x => μ.expect (fun y => G (x,y)))=_
  simp only [h]
  exact graphLaw_vertex_uniform triangle (triangle_nonempty hn) i (fun a => (FiniteLaw.uniform (ZMod p)).expect (g a))

/-- Under the unconditioned product of triangles the two selected labels are
independent and uniform, in the physical order of the individual score. -/
theorem soft_pair_marginal (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (j : Fin 3) (g : ZMod p×ZMod p → ℝ) :
    (softLaw hn).expect (fun x => g (labels j x)) =
      (FiniteLaw.uniform (ZMod p)).expect (fun a => (FiniteLaw.uniform (ZMod p)).expect (fun b => g (a,b))) := by
  fin_cases j
  · exact soft_two hn 0 2 (fun a b => g (a,b))
  · exact (soft_two hn 2 0 (fun a b => g (b,a))).trans (expect_comm _ _ (fun a b => g (b,a)))
  · exact soft_two hn 1 1 (fun a b => g (a,b))

private def shared (a b : ZMod p×ZMod p) : Prop := a.1=b.1 ∨ a.1=b.2 ∨ a.2=b.1 ∨ a.2=b.2
private def doubleHit (a b : ZMod p×ZMod p) : Prop := b=a ∨ b=a.swap
private instance (a b : ZMod p×ZMod p) : Decidable (shared a b) := by unfold shared; infer_instance
private instance (a b : ZMod p×ZMod p) : Decidable (doubleHit a b) := by unfold doubleHit; infer_instance

omit [Fact p.Prime] in
private theorem shared_of_hits (j : Fin 3) (x y : Chart (ZMod p)) (h : hits (selectedPins j) x y) :
    shared (labels j x) (labels j y) := by
  obtain ⟨⟨v,w⟩,hm,he⟩ := h
  obtain ⟨hv,hw⟩ := mem_product.mp hm
  simp only [selectedSlots,mem_insert,mem_singleton] at hv hw
  obtain rfl|rfl := hv <;> obtain rfl|rfl := hw <;> unfold shared labels <;> dsimp only <;> tauto

private theorem single {x y : ZMod p×ZMod p} (hp2 : p≠2) (hh : shared x y) (h : ¬doubleHit x y) :
    |pairScore x y| ≤ 2/Real.sqrt (p:ℝ) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  have hF : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
  have hs (v w z : ZMod p) (hwz : w≠z) : |pairScore (v,w) (v,z)|≤2/Real.sqrt (p:ℝ) := by
    simpa only [ZMod.card] using one_collision_score hF (a:=v) hwz
  rcases hh with e|e|e|e <;> dsimp only at e
  · subst c; exact hs _ _ _ (fun h' => h (Or.inl (Prod.ext rfl h'.symm)))
  · subst d; rw [←score_swap (a,b) (c,a)]
    exact hs _ _ _ (fun h' => h (Or.inr (Prod.ext h'.symm rfl)))
  · subst c; rw [←score_swap_first (a,b) (b,d)]
    exact hs _ _ _ (fun h' => h (Or.inr (Prod.ext rfl h'.symm)))
  · subst d; rw [←score_swap_first (a,b) (c,b),←score_swap (a,b).swap (c,b)]
    exact hs _ _ _ (fun h' => h (Or.inl (Prod.ext h'.symm rfl)))

private theorem spike_bound (a b : ZMod p×ZMod p) (hab : a.1≠a.2) (h : doubleHit a b) :
    |pairScore a b| ≤ Real.sqrt (p:ℝ) := by
  have hsame : |pairScore a a| ≤ Real.sqrt (p:ℝ) := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hp0 : (0:ℝ)<p := by linarith only [h2]
    obtain ⟨a,b⟩ := a
    rw [spike_score hab,ZMod.card,abs_of_nonneg (div_nonneg (by linarith only [h2]) (Real.sqrt_nonneg _)),
      div_le_iff₀ (Real.sqrt_pos.mpr hp0),Real.mul_self_sqrt hp0.le]
    linarith
  rcases h with h|h <;> subst b
  · exact hsame
  · rwa [score_swap]

private noncomputable def mark (b : Prop) [Decidable b] : ℝ := if b then 1 else 0

private theorem hit_expect (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (j : Fin 3) (a : ZMod p×ZMod p) :
    (softLaw hn).expect (fun y => mark (shared a (labels j y))) ≤ 4/(p:ℝ) ∧
    (softLaw hn).expect (fun y => mark (doubleHit a (labels j y))) ≤ 2/(p:ℝ)^2 := by
  let L := FiniteLaw.uniform (ZMod p)
  have one (c : ZMod p) : L.expect (fun z => mark (z=c))=1/(p:ℝ) := by
    rw [FiniteLaw.expect_uniform]; simp [mark]
  have two (c d : ZMod p) :
      L.expect (fun s => L.expect (fun t => mark (s=c)*mark (t=d))) = 1/(p:ℝ)^2 := by
    simp only [FiniteLaw.expect_const_mul,one,FiniteLaw.expect_mul_const]
    ring
  rw [soft_pair_marginal hn j (fun b => mark (shared a b)),soft_pair_marginal hn j (fun b => mark (doubleHit a b))]
  constructor
  · calc _ ≤ L.expect (fun s => L.expect (fun t => mark (s=a.1)+mark (t=a.1)+mark (s=a.2)+mark (t=a.2))) := by
           apply L.expect_mono; intro s; apply L.expect_mono; intro t
           unfold mark shared; dsimp only; split_ifs <;> norm_num; grind
         _ = _ := by simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,one]; ring
  · calc _ ≤ L.expect (fun s => L.expect (fun t => mark (s=a.1)*mark (t=a.2)+mark (s=a.2)*mark (t=a.1))) := by
           apply L.expect_mono; intro s; apply L.expect_mono; intro t
           obtain ⟨c,d⟩ := a; unfold mark doubleHit; simp only [Prod.mk.injEq,Prod.swap_prod_mk]
           split_ifs <;> norm_num <;> grind
         _ = _ := by simp only [FiniteLaw.expect_add,two]; ring

private theorem score_cost (u H t : ℝ) (hu : 0≤u) (ht : |H|≤t) :
    |(1+u*H)^2-1| ≤ 2*u*t+u^2*t^2 := by
  rw [show (1+u*H)^2-1=(2*u)*H+u^2*H^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*u),abs_of_nonneg (by positivity : 0≤u^2*H^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (mul_le_mul_of_nonneg_left ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ht 2)) (sq_nonneg u))

/-- The complete selected-collision contribution `Csc q` in the resummed
physical expansion. The joint density of two exact label matches supplies the
extra factor of inverse prime size needed at the spike. -/
theorem selected_deletion_row (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (x : Chart (ZMod p)) (hx : good x) (j : Fin 3) (u : ℝ) (hu : 0≤u) :
    let q := 1/(p:ℝ)
    let r := 1/Real.sqrt (p:ℝ)
    (softLaw hn).expect (fun y => |selectedDeletion u j x y|) ≤
      (128*Layer.MPhi q+8*Layer.dMu q^2*(1+q)^5+127*(20*u*r+16*u^2*q+2*u^2))*q := by
  let μ := softLaw hn
  let A := labels j x
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let S := 4*u*r+4*u^2*q
  let D := 2*u*Real.sqrt (p:ℝ)+u^2*(p:ℝ)
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr2 : r^2=q := by dsimp only [r,q]; rw [div_pow,one_pow,Real.sq_sqrt hp0.le]
  have hS : 0≤S := by dsimp only [S,r,q]; positivity
  have hD : 0≤D := by dsimp only [D]; positivity
  have hneq : A.1≠A.2 := fun e => (by decide +kernel : ∀ k : Fin 3,slot k.val≠slot (k.val+3)) j
    (((mem_injLabellings_iff_feasible _ _).1 hx).1 _ (mem_univ _) _ (mem_univ _) e)
  let singleFlag (y : Chart (ZMod p)) := mark (shared A (labels j y))
  let doubleFlag (y : Chart (ZMod p)) := mark (doubleHit A (labels j y))
  have hf (y : Chart (ZMod p)) : |selectedDeletion u j x y| ≤ removed (selectedPins j) x y+
      127*(S*singleFlag y+D*doubleFlag y) := by
    have h1 : 0 ≤ singleFlag y := by unfold singleFlag mark; split <;> norm_num
    have h2 : 0≤doubleFlag y := by unfold doubleFlag mark; split <;> norm_num
    have hprod : 0 ≤ SpectralD.Cx.prodKer L21.cut x y := by
      rw [product_components h3]; exact mul_nonneg (phi_nonneg _ _) (phi_nonneg _ _)
    by_cases hs : hits (selectedPins j) x y
    · have hsh := shared_of_hits j x y hs
      have hflag : singleFlag y=1 := ite_eq_left hsh
      have hcost : |tiltFactor u j x y-1| ≤ S*singleFlag y+D*doubleFlag y := by
        by_cases hd : doubleHit A (labels j y)
        · have hsp := score_cost u _ (Real.sqrt (p:ℝ)) hu (spike_bound A (labels j y) hneq hd)
          rw [Real.sq_sqrt hp0.le] at hsp
          exact hsp.trans (by rw [hflag,show doubleFlag y=1 from ite_eq_left hd,mul_one,mul_one]; exact le_add_of_nonneg_left hS)
        · have hsp := score_cost u _ _ hu (single (p:=p) (by omega) hsh hd)
          have he : 2/Real.sqrt (p:ℝ)=2*r := by dsimp only [r]; ring
          rw [he,mul_pow,hr2] at hsp
          rw [hflag,show doubleFlag y=0 from ite_eq_right hd,mul_zero,add_zero,mul_one]
          exact hsp.trans_eq (by unfold S; ring)
      have hk : |phiEven x y+phiOdd x y-1|≤127 := by
        unfold phiEven phiOdd
        apply abs_le.mpr
        exact ⟨by linarith only [phi_nonneg (charts x).1 (charts y).1,phi_nonneg (charts x).2 (charts y).2],
          by linarith only [phi_le_64 (charts x).1 (charts y).1,phi_le_64 (charts x).2 (charts y).2]⟩
      rw [selectedDeletion,removed,ite_eq_left hs,ite_eq_left hs]
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg hprod,abs_mul]
      exact add_le_add_right (mul_le_mul hk hcost (abs_nonneg _) (by norm_num)) _
    · rw [selectedDeletion,removed,ite_eq_right hs,ite_eq_right hs,abs_zero,zero_add]
      positivity
  have hflags := hit_expect hn j A
  have heval : 1/(p:ℝ)*Real.sqrt (p:ℝ) = r := by
    dsimp only [r]; rw [show 1/(p:ℝ)*Real.sqrt (p:ℝ)=Real.sqrt (p:ℝ)/p by ring,Real.sqrt_div_self',one_div]
  have hc : S*(4/(p:ℝ))+D*(2/(p:ℝ)^2)=(20*u*r+16*u^2*q+2*u^2)*q := by
    have hpq : (p:ℝ)*q=1 := by dsimp only [q]; field_simp
    have h₁ : q*Real.sqrt (p:ℝ)=r := heval
    have h₂ : 4/(p:ℝ)=4*q := by dsimp only [q]; ring
    have h₃ : 2/(p:ℝ)^2=2*q^2 := by dsimp only [q]; ring
    rw [h₂,h₃]; dsimp only [S,D]
    linear_combination 4*u*q*h₁+2*u^2*q*hpq
  calc _ ≤ μ.expect (fun y => removed (selectedPins j) x y+127*(S*singleFlag y+D*doubleFlag y)) := μ.expect_mono hf
       _ = μ.expect (removed (selectedPins j) x)+127*(S*μ.expect singleFlag+D*μ.expect doubleFlag) := by
         simp only [FiniteLaw.expect_add,FiniteLaw.expect_const_mul]
       _ ≤ (128*Layer.MPhi q+8*Layer.dMu q^2*(1+q)^5)*q+
           127*(S*(4/(p:ℝ))+D*(2/(p:ℝ)^2)) := add_le_add (selected_removed_row h3 hn x hx j)
         (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hflags.1 hS)
           (mul_le_mul_of_nonneg_left hflags.2 hD)) (by norm_num))
       _ = _ := by rw [hc]; ring

/-- The two possible unordered-pair spikes in a product of two triangles. -/
theorem double_mass (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (j : Fin 3)
    (a : ZMod p×ZMod p) :
    (softLaw hn).expect (fun y => if labels j y=a ∨ labels j y=a.swap then (1:ℝ) else 0)≤2/(p:ℝ)^2 :=
  (hit_expect hn j a).2

theorem double_score (a b : ZMod p×ZMod p) (hab : a.1≠a.2) (he : b=a ∨ b=a.swap) :
    |pairScore a b|≤Real.sqrt (p:ℝ) := spike_bound a b hab he

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
