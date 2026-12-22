module

public import Supplement.SelectedMiddleRootTiltBase
public import Sarkozy.JointRows.CollBridge

/-! The induced physical layer half is the product of two directed Paley
triangle laws conditioned on six distinct labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Peyre
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def triangle : OrientedGraph (Fin 3) where
  E := univ.filter fun e => e.2=e.1+1
  loopless := by decide +kernel
  oriented := by decide +kernel

def even (k : Fin 3) := slot (evenBase k)
def odd (k : Fin 3) := slot (oddBase k)
def atIdx (v : L21.Half) := baseIdx v.val.1
abbrev Chart (F : Type*) := L21.Half → F
abbrev Config (F : Type*) := Fin 3 → F

private theorem geometry : (∀ v, (if (atIdx v).1 then even (atIdx v).2 else odd (atIdx v).2)=v) ∧
    (∀ k, atIdx (even k)=(true,k) ∧ atIdx (odd k)=(false,k)) ∧
    (∀ a b : L21.Half,(a,b) ∈ L21.cut.halfGraph.E ↔ (atIdx a).1=(atIdx b).1 ∧ (atIdx b).2=(atIdx a).2+1) ∧
    (∀ k,(even k,even (k+1)) ∈ L21.cut.halfGraph.E ∧ (odd k,odd (k+1)) ∈ L21.cut.halfGraph.E) ∧
    (Function.Injective even ∧ Function.Injective odd) := by decide +kernel

def charts : Chart F ≃ (Config F × Config F) where
  toFun x := (x ∘ even,x ∘ odd)
  invFun b v := if (atIdx v).1 then b.1 (atIdx v).2 else b.2 (atIdx v).2
  left_inv x := by
    funext v; have h := geometry.1 v
    by_cases hb : (atIdx v).1 <;> simp only [hb,Bool.false_eq_true,↓reduceIte,Function.comp_apply] at h ⊢ <;> rw [h]
  right_inv b := by
    apply Prod.ext <;> funext k <;> dsimp only [Function.comp_apply] <;>
      simp only [(geometry.2.1 k).1,(geometry.2.1 k).2,Bool.false_eq_true,↓reduceIte]

/-- The six physical labels are feasible precisely when both triangles are
feasible and no label occurs in both triangles. -/
theorem mem_half (x : Chart F) :
    x ∈ injLabellings F L21.cut.halfGraph ↔ (charts x).1 ∈ injLabellings F triangle ∧
      (charts x).2 ∈ injLabellings F triangle ∧ ∀ i j,x (even i) ≠ x (odd j) := by
  simp only [mem_injLabellings_iff_feasible,Feasible,mem_univ,forall_const]
  constructor
  · rintro ⟨hi,he⟩
    have hf : Function.Injective x := fun a b h => hi a b h
    refine ⟨⟨fun a b hab => geometry.2.2.2.2.1 (hf hab),?_⟩,
      ⟨fun a b hab => geometry.2.2.2.2.2 (hf hab),?_⟩,?_⟩
    · rintro ⟨a,b⟩ hab
      have hb : b=a+1 := (mem_filter.mp hab).2
      subst b
      exact he (even a,even (a+1)) (geometry.2.2.2.1 a).1
    · rintro ⟨a,b⟩ hab
      have hb : b=a+1 := (mem_filter.mp hab).2
      subst b
      exact he (odd a,odd (a+1)) (geometry.2.2.2.1 a).2
    · intro i j h
      have h' := congrArg atIdx (hf h)
      rw [(geometry.2.1 i).1,(geometry.2.1 j).2] at h'
      exact Bool.noConfusion (congrArg Prod.fst h')
  · rintro ⟨⟨i₁,e₁⟩,⟨i₂,e₂⟩,hd⟩
    constructor
    · intro a b hab
      have ha := geometry.1 a
      have hb := geometry.1 b
      cases hA : (atIdx a).1 <;> cases hB : (atIdx b).1 <;>
        simp only [hA,hB,Bool.false_eq_true,↓reduceIte] at ha hb <;> rw [←ha,←hb] at hab
      · exact ha.symm.trans ((congrArg odd (i₂ _ _ hab)).trans hb)
      · exact False.elim (hd _ _ hab.symm)
      · exact False.elim (hd _ _ hab)
      · exact ha.symm.trans ((congrArg even (i₁ _ _ hab)).trans hb)
    · rintro ⟨a,b⟩ hab
      obtain ⟨heq, hs⟩ := (geometry.2.2.1 a b).1 hab
      have ha := geometry.1 a
      have hb := geometry.1 b
      have ht : ((atIdx a).2,(atIdx b).2) ∈ triangle.E := mem_filter.mpr ⟨mem_univ _,hs⟩
      cases hA : (atIdx a).1 <;> rw [← heq,hA] at hb <;> rw [hA] at ha
      · simp only [Bool.false_eq_true,↓reduceIte] at ha hb
        have h := e₂ _ ht
        change quadraticChar F (x (odd (atIdx b).2) - x (odd (atIdx a).2)) = 1 at h
        rwa [hb,ha] at h
      · simp only [↓reduceIte] at ha hb
        have h := e₁ _ ht
        change quadraticChar F (x (even (atIdx b).2) - x (even (atIdx a).2)) = 1 at h
        rwa [hb,ha] at h

theorem triangle_nonempty (hn : (injLabellings F L21.cut.halfGraph).Nonempty) :
    (injLabellings F triangle).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨(charts x).1,((mem_half x).1 hx).1⟩

/-- Independent cyclic triangle laws in the actual layer half chart. -/
noncomputable def softLaw (hn : (injLabellings F L21.cut.halfGraph).Nonempty) : FiniteLaw (Chart F) :=
  let t := graphLaw triangle (triangle_nonempty hn)
  { weight := fun x => (t.product t).weight (charts x)
    nonneg := fun x => (t.product t).nonneg (charts x)
    total := (Equiv.sum_comp charts (t.product t).weight).trans (t.product t).total }

theorem soft_expect (hn : (injLabellings F L21.cut.halfGraph).Nonempty) (g : Config F × Config F → ℝ) :
    (softLaw hn).expect (g ∘ charts) =
      ((graphLaw triangle (triangle_nonempty hn)).product (graphLaw triangle (triangle_nonempty hn))).expect g :=
  Equiv.sum_comp charts (fun b => ((graphLaw triangle (triangle_nonempty hn)).product
    (graphLaw triangle (triangle_nonempty hn))).weight b * g b)

def good (x : Chart F) := x ∈ injLabellings F L21.cut.halfGraph
noncomputable instance : DecidablePred (good (F:=F)) := fun x => inferInstanceAs (Decidable (x ∈ injLabellings F L21.cut.halfGraph))

private theorem feasible_components (hn : (injLabellings F L21.cut.halfGraph).Nonempty) (x : Chart F)
    (hx : (softLaw hn).weight x ≠ 0) :
    (charts x).1 ∈ injLabellings F triangle ∧ (charts x).2 ∈ injLabellings F triangle := by
  let t := graphLaw triangle (triangle_nonempty hn)
  have h12 : t.weight (charts x).1 ≠ 0 ∧ t.weight (charts x).2 ≠ 0 := mul_ne_zero_iff.mp hx
  have h (b : Config F) (hb : t.weight b ≠ 0) : b ∈ injLabellings F triangle := by
    by_contra hh
    exact hb (by simp [t,graphLaw,hh])
  exact ⟨h _ h12.1,h _ h12.2⟩

theorem good_iff_injective (hn : (injLabellings F L21.cut.halfGraph).Nonempty) (x : Chart F)
    (hx : (softLaw hn).weight x ≠ 0) : good x ↔ Function.Injective x := by
  constructor
  · intro h a b he
    exact ((mem_injLabellings_iff_feasible _ _).mp h).1 _ (mem_univ _) _ (mem_univ _) he
  · intro hi
    have ht := feasible_components hn x hx
    exact (mem_half x).2 ⟨ht.1,ht.2,fun i j => hi.ne ((by decide +kernel : ∀ i j,even i ≠ odd j) i j)⟩

private noncomputable def hit (x : Chart F) (ij : Fin 3×Fin 3) : ℝ := if x (even ij.1)=x (odd ij.2) then 1 else 0

private theorem hit_prob (hn : (injLabellings F L21.cut.halfGraph).Nonempty) (ij : Fin 3×Fin 3) :
    (softLaw hn).expect (fun x => hit x ij) = 1/(Fintype.card F : ℝ) := by
  let t := graphLaw triangle (triangle_nonempty hn)
  let J (b : Config F × Config F) : ℝ := if b.1 ij.1=b.2 ij.2 then 1 else 0
  have hy (a : Config F) : t.expect (fun b => J (a,b)) = 1/(Fintype.card F : ℝ) := by
    have h := graphLaw_vertex_uniform triangle (triangle_nonempty hn) ij.2
      (fun z => if a ij.1=z then (1:ℝ) else 0)
    rw [FiniteLaw.expect_uniform] at h
    simpa only [sum_ite_eq,mem_univ,↓reduceIte] using h
  calc _ = (t.product t).expect J := soft_expect hn J
       _ = _ := by rw [FiniteLaw.expect_product]; simp only [hy,FiniteLaw.expect_const]

/-- At most nine cross-component coordinate collisions can destroy a half. -/
theorem bad_mass (hn : (injLabellings F L21.cut.halfGraph).Nonempty) :
    ∑ x ∈ univ.filter (fun x : Chart F => ¬good x),(softLaw hn).weight x ≤ 9/(Fintype.card F : ℝ) := by
  classical
  let μ := softLaw hn
  rw [sum_filter]
  calc _ ≤ μ.expect (fun x => ∑ ij,hit x ij) := by
           apply sum_le_sum
           intro x _
           have hz (ij : Fin 3×Fin 3) : 0 ≤ hit x ij := by unfold hit; split <;> norm_num
           by_cases hg : good x
           · simp only [hg,not_true_eq_false,↓reduceIte]
             exact mul_nonneg (μ.nonneg x) (sum_nonneg fun k _ => hz k)
           simp only [hg,not_false_eq_true,↓reduceIte]
           by_cases hx : μ.weight x = 0
           · simp only [show (softLaw hn).weight x = 0 from hx,hx,zero_mul,le_refl]
           have ht := feasible_components hn x hx
           have hex : ∃ a b,x (even a)=x (odd b) := by
             by_contra! hnc
             exact hg ((mem_half x).2 ⟨ht.1,ht.2,hnc⟩)
           obtain ⟨a,b,hab⟩ := hex
           have hs := single_le_sum (f:=hit x) (fun k _ => hz k) (mem_univ (a,b))
           rw [show hit x (a,b)=1 by simp [hit,hab]] at hs
           simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (μ.nonneg x)
       _ = ∑ ij,(softLaw hn).expect (fun x => hit x ij) := Peyre.expect_sum _ _ _
       _ = _ := by simp only [hit_prob,sum_const,card_univ,show Fintype.card (Fin 3×Fin 3)=9 by decide +kernel,
         nsmul_eq_mul]; ring

/-- The quantitative conditioning gate for the actual physical layer half. -/
theorem half_gate (hn : (injLabellings F L21.cut.halfGraph).Nonempty) :
    Layer.hm (1/(Fintype.card F : ℝ)) ≤ prob (softLaw hn) good := by
  classical
  rw [prob_eq_filter_sum]
  have h := sum_filter_add_sum_filter_not univ (good (F:=F)) (softLaw hn).weight
  rw [(softLaw hn).total] at h
  unfold Layer.hm
  rw [← div_eq_mul_one_div]
  linarith only [h,bad_mass hn]

/-- The conditioned law is exactly the physical induced graph law. -/
theorem conditioned (hn : (injLabellings F L21.cut.halfGraph).Nonempty)
    (hP : 0 < prob (softLaw hn) good) :
    graphLaw L21.cut.halfGraph hn = condLaw (softLaw hn) good hP := by
  apply law_ext; intro x
  have h := JointRows.Coll.condLaw_weight_of_const (softLaw hn) good (injLabellings F L21.cut.halfGraph)
    (fun _ => Iff.rfl) (fun a b ha hb => by
      obtain ⟨ha₁,ha₂,_⟩ := (mem_half a).1 ha
      obtain ⟨hb₁,hb₂,_⟩ := (mem_half b).1 hb
      simp only [softLaw,FiniteLaw.product,graphLaw,ha₁,ha₂,hb₁,hb₂,↓reduceIte]) hP x
  rw [h]
  simp only [graphLaw,one_div]

/-- The law equality and both restriction gates, in the notation of the layer proposition. -/
theorem physical_half {p : ℕ} [Fact p.Prime] (hp : 9 < p)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    let nh := L21.cut.half_nonempty hn
    ∃ hP : 0 < prob (softLaw nh) good, L21.cut.halfLaw hn = condLaw (softLaw nh) good hP ∧
      Layer.hm (1/(p:ℝ)) ≤ prob (softLaw nh) good := by
  let nh := L21.cut.half_nonempty hn
  have h := half_gate nh
  rw [ZMod.card] at h
  have hpos : 0 < Layer.hm (1/(p:ℝ)) := by
    have h9 : (9:ℝ)<p := by exact_mod_cast hp
    unfold Layer.hm
    rw [← div_eq_mul_one_div,sub_pos,div_lt_one (by linarith only [h9])]
    exact h9
  exact ⟨hpos.trans_le h,conditioned nh (hpos.trans_le h),h⟩

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
