module

public import Supplement.SelectedMiddleL10TriangleComparison
public import Supplement.SelectedMiddleL10TriangleGate
public import Supplement.SelectedMiddleL10Reduction

/-! The sharp lower Rayleigh bound for the physical injective one-layer chamber
operator, obtained by deleting collisions from a pair of independent triangles. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PartV
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev configs (p : ℕ) [Fact p.Prime] := injLabellings (ZMod p) cut.halfGraph
abbrev Config (p : ℕ) [Fact p.Prime] := ↥(configs p)
private noncomputable abbrev H (p : ℕ) [Fact p.Prime] : ℝ := (configs p).card
private noncomputable abbrev full (p : ℕ) [Fact p.Prime] : ℝ := (injLabellings (ZMod p) cut.G).card

private noncomputable def obs : Config p ↪ Obs p where
  toFun x := (⟨(x.1 (v 0),x.1 (v 2)),
      ((mem_injLabellings_iff_feasible _ _).mp x.property).2 (v 0,v 2) (by decide +kernel) (mem_univ _) (mem_univ _)⟩,x.1 (v 1))
  inj' := by
    intro x y h
    have h0 := congrArg (fun o : Obs p => o.1.val.1) h
    have h2 := congrArg (fun o : Obs p => o.1.val.2) h
    have h1 := congrArg Prod.snd h
    apply Subtype.ext
    funext a
    obtain ⟨j,rfl⟩ := MiddlePrimeInputs.halfAt10_bij.surjective a
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

private theorem M_le (h3 : p%4=3) : M p ≤ (p:ℝ)^2*(p-1)/2 := by
  let code := fun (e : Arc p) => (e.val.1,e.val.2-e.val.1)
  have hinj : Function.Injective code := by
    rintro ⟨⟨u,v⟩,hu⟩ ⟨⟨w,z⟩,hz⟩ hh
    have e : u=w ∧ v-u=z-w := by simpa only [code,Prod.mk.injEq] using hh
    obtain ⟨rfl,he⟩ := e
    exact Subtype.ext (Prod.ext rfl (sub_left_inj.mp he))
  have h := card_le_card_of_injOn (s:=univ) (t:=(univ : Finset (ZMod p)) ×ˢ Triangles.out (ZMod p)) code
    (fun e _ => mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by exact (congrArg (quadraticChar (ZMod p)) (sub_zero (e.val.2-e.val.1))).trans e.property⟩⟩) hinj.injOn
  rw [card_univ,card_product,card_univ,ZMod.card] at h
  have hh : (Fintype.card (Arc p):ℝ) ≤ (p:ℝ)*(Triangles.out (ZMod p)).card := by exact_mod_cast h
  have ho := TraceMixing.card_out (by rw [ZMod.ringChar_zmod_n]; omega : ringChar (ZMod p) ≠ 2) (0:ZMod p)
  change 2*((Triangles.out (ZMod p)).card:ℤ) = _ at ho
  rw [ZMod.card] at ho
  have ho' : 2*((Triangles.out (ZMod p)).card:ℝ) = (p:ℝ)-1 := by exact_mod_cast ho
  have hle := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg p : (0:ℝ) ≤ p)
  change (Fintype.card (Arc p):ℝ)*p ≤ _
  rw [show ((Triangles.out (ZMod p)).card:ℝ) = (p-1:ℝ)/2 by linarith] at hle
  linarith only [hle]

private theorem scale (hp : 100 ≤ p) (h3 : p%4=3) (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    H p / full p ≤ (1+10/(p:ℝ)) * ((4*(p:ℝ)/(p+1))*(4*(p:ℝ)/(p+1))/M p) := by
  have hpR : (100:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hf : 0 < full p := Nat.cast_pos.mpr (card_pos.mpr hne)
  obtain ⟨hH,hF⟩ := Triangles.physical_counts (show 9 ≤ p by omega) h3
  have hb : 0 ≤ (p:ℝ)^2*(p-1)/2 := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  have hn := mul_le_mul hH (M_le h3) M_pos.le hb
  change H p * M p ≤ _ at hn
  change _ ≤ full p at hF
  rw [← mul_div_assoc,div_le_div_iff₀ hf M_pos]
  apply hn.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hF (by positivity))
  field_simp
  let q : ℝ := p-100
  have hq : 0 ≤ q := by dsimp [q]; linarith
  rw [show (p:ℝ) = q+100 by dsimp [q]; ring]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem K_present {x y : Config p} (h : cut.CutOK x.val y.val) :
    incident (obs x).1 (obs y).2 ∧ incident (obs y).1 (obs x).2 := by
  have edgeQ (i j : Fin 3) (he : edge i j ∈ cut.crossPairs) := h.2 (edge i j) he
  have h01 := edgeQ 0 1 (by decide +kernel)
  have h21 := edgeQ 2 1 (by decide +kernel)
  have h10 := edgeQ 1 0 (by decide +kernel)
  have h12 := edgeQ 1 2 (by decide +kernel)
  change quadraticChar (ZMod p) (((cut.sgn (v 0) (v 1)):ZMod p)*(y.val (v 1)-x.val (v 0))) = 1 at h01
  change quadraticChar (ZMod p) (((cut.sgn (v 2) (v 1)):ZMod p)*(y.val (v 1)-x.val (v 2))) = 1 at h21
  change quadraticChar (ZMod p) (((cut.sgn (v 1) (v 0)):ZMod p)*(y.val (v 0)-x.val (v 1))) = 1 at h10
  change quadraticChar (ZMod p) (((cut.sgn (v 1) (v 2)):ZMod p)*(y.val (v 2)-x.val (v 1))) = 1 at h12
  rw [show cut.sgn (v 0) (v 1) = -1 by decide +kernel,Int.cast_neg,Int.cast_one,neg_one_mul] at h01
  rw [show cut.sgn (v 2) (v 1) = 1 by decide +kernel,Int.cast_one,one_mul] at h21
  rw [show cut.sgn (v 1) (v 0) = 1 by decide +kernel,Int.cast_one,one_mul] at h10
  rw [show cut.sgn (v 1) (v 2) = -1 by decide +kernel,Int.cast_neg,Int.cast_one,neg_one_mul] at h12
  have rev (a b : ZMod p) (h : quadraticChar _ (-(a-b)) = 1) : quadraticChar _ (b-a) = 1 :=
    (congrArg (quadraticChar (ZMod p)) (neg_sub a b)).symm.trans h
  exact ⟨⟨h21,rev _ _ h01⟩,⟨rev _ _ h12,h10⟩⟩

private noncomputable def A (x y : Config p) := (H p/full p)*cut.cutK x.val y.val

private theorem A_dom (hp : 100 ≤ p) (h3 : p%4=3) (hne : (injLabellings (ZMod p) cut.G).Nonempty)
    (x y : Config p) : A x y ≤ (1+10/(p:ℝ))*raw (obs x) (obs y) := by
  by_cases h : cut.CutOK x.val y.val
  · obtain ⟨h₁,h₂⟩ := K_present h
    unfold A Cuts.SpecData.cutK raw K
    rw [ite_eq_left h,ite_eq_left h₁,ite_eq_left h₂,mul_one]
    exact scale hp h3 hne
  · unfold A Cuts.SpecData.cutK
    rw [ite_eq_right h,mul_zero]
    exact mul_nonneg (by positivity) (raw_nonnegative _ _)

private theorem weight_on (hne : (injLabellings (ZMod p) cut.G).Nonempty) (x : Config p) :
    (cut.halfLaw hne).weight x.val = (H p)⁻¹ := by
  change (if x.val ∈ configs p then 1/H p else 0) = _
  rw [ite_eq_left x.property,one_div]

private theorem weight_off (hne : (injLabellings (ZMod p) cut.G).Nonempty) (x : Half → ZMod p) (hx : x ∉ configs p) :
    (cut.halfLaw hne).weight x = 0 := by
  change (if x ∈ configs p then 1/H p else 0) = _
  rw [ite_eq_right hx]

private theorem single (hne : (injLabellings (ZMod p) cut.G).Nonempty) (x y : Config p) :
    (cut.cutK x.val y.val / cut.cutZ hne) / H p = A x y := by
  have hh : 0 < H p := Nat.cast_pos.mpr (card_pos.mpr (cut.half_nonempty hne))
  have hf : 0 < full p := Nat.cast_pos.mpr (card_pos.mpr hne)
  rw [cut.cutZ_eq]
  change (_ / (full p/(H p)^2)) / H p = (H p/full p)*_
  field_simp

private theorem actual_row (hne : (injLabellings (ZMod p) cut.G).Nonempty) (x : Config p) :
    ∑ y,A x y = density hne x.val := by
  rw [density,rowFun,Cuts.SpecData.halfLaw,Cuts.SpecData.graphLaw_expect']
  have s := sum_coe_sort (configs p) (fun y => cut.cutK x.val y/cut.cutZ hne)
  rw [← s]
  simp only [sum_div]
  exact sum_congr rfl fun y _ => (single hne x y).symm

private theorem supported_sum (f : (Half → ZMod p) → ℝ) (hf : ∀ x, x ∉ configs p → f x = 0) :
    ∑ x,f x = ∑ x : Config p,f x.val := by
  rw [sum_coe_sort]
  exact (sum_subset (subset_univ _) (fun x _ hx => hf x hx)).symm

private theorem physical_form (hne : (injLabellings (ZMod p) cut.G).Nonempty)
    (u : EuclideanSpace ℝ (Half → ZMod p)) :
    ⟪u,Spectral.cutOp cut hne u⟫_ℝ =
      ∑ x : Config p,∑ y : Config p,u.ofLp x.val*A x y*u.ofLp y.val := by
  let μ := cut.halfLaw hne
  let B := fun x y => u.ofLp x * (Real.sqrt (μ.weight x) * (cut.cutK x y / cut.cutZ hne) *
      Real.sqrt (μ.weight y)) * u.ofLp y
  have out (x : Half → ZMod p) (hx : x ∉ configs p) : ∑ y,B x y = 0 := by
    simp only [B,μ,weight_off hne x hx,Real.sqrt_zero,zero_mul,mul_zero,sum_const_zero]
  have inside (x : Config p) : ∑ y,B x.val y = ∑ y : Config p,B x.val y.val := by
    apply supported_sum
    intro y hy
    simp only [B,μ,weight_off hne y hy,Real.sqrt_zero,mul_zero,zero_mul]
  rw [Spectral.cutOp,Spectral.inner_kernelOp]
  change ∑ x,∑ y,B x y = _
  rw [supported_sum _ out]
  simp only [inside]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  dsimp only [B,μ]
  rw [weight_on hne x,weight_on hne y,← single hne x y]
  have hh := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg (configs p).card))
  change √((H p)⁻¹)*√((H p)⁻¹) = (H p)⁻¹ at hh
  calc _ = u.ofLp x.val * ((cut.cutK x.val y.val / cut.cutZ hne) * (√((H p)⁻¹)*√((H p)⁻¹))) * u.ofLp y.val := by ring
       _ = _ := by rw [hh]; ring

/-- Lower Rayleigh bound on the physical injective operator. The scale loss is
at most 10/p and the norm of the deleted nonnegative kernel is at most 74/p. -/
theorem physical_lower (hp : 128 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) (u : EuclideanSpace ℝ (Half → ZMod p)) :
    -((1+10/(p:ℝ))*Real.sqrt (3/(p:ℝ))+74/(p:ℝ))*‖u‖^2 ≤ ⟪u,Spectral.cutOp cut hne u⟫_ℝ := by
  let t := 1+10/(p:ℝ)
  let d := 74/(p:ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have pr := compression_deletion obs raw A (s:=Real.sqrt (3/(p:ℝ))) (t:=t) (d:=d)
    (by dsimp [t]; positivity) hd raw_nonnegative
    (fun x y => by rw [raw_symm (obs x) (obs y)]; dsimp only [A]; rw [cut.cutK_symm x.val y.val])
    (A_dom (by omega) h3 hne) (fun x => (raw_row h3 x).le)
    (fun x => by rw [actual_row hne]; have h := (density_bounds (by omega) h3 w hne x.property).1
                 dsimp only [t,d]; calc _ = 1-64/(p:ℝ) := by ring
                                        _ ≤ _ := h)
    (raw_lower h3) (fun x => u.ofLp x.val)
  rw [physical_form hne]
  have hnorm : (∑ x : Config p,(u.ofLp x.val)^2) ≤ ‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,sum_coe_sort (configs p) (fun x => (u.ofLp x)^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  exact (mul_le_mul_of_nonpos_left hnorm (neg_nonpos.mpr (by positivity))).trans pr

/-- Physical lower Rayleigh cap on every published one-layer middle row. -/
theorem selected_lower (i : Fin 33) (hp : pieceStart i ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    Lower i p := by
  intro hne u
  have hp24 := (MiddlePrimeInputs.pieceStart_ge i).trans hp
  exact (mul_le_mul_of_nonneg_right (neg_le_neg (lower_gate i hp)) (sq_nonneg _)).trans
    (physical_lower (by omega) h3 w hne u)

/-- Both sides of the sharp single-prime bound on the actual physical operator. -/
theorem selected_cap (i : Fin 33) (hp : pieceStart i ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    AtPrime i .one p := (one_iff_lower i hp h3 w).2 (selected_lower i hp h3 w)

end Sarkozy.RecordInduction.MiddleRoot.L10.Incidence

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV Sarkozy.Labellings

/-- The middle root input now consists solely of the two cuts of the
two-layer law on the selected physical primes. -/
def TwoLayerPrimeEstimates : Prop :=
  ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    AtPrime i .chamber p ∧ AtPrime i .layer p

theorem twoLayerPrimeEstimates_iff (w : Target.Weil) : TwoLayerPrimeEstimates ↔ PrimeEstimates := by
  constructor
  · intro h i p _ h3 hp hstop c
    cases c with
    | one => exact L10.Incidence.selected_cap i hp h3 (weilBound_of_target w p (by omega))
    | chamber => exact (h i p h3 hp hstop).1
    | layer => exact (h i p h3 hp hstop).2
  · intro h i p _ h3 hp hstop
    exact ⟨h i p h3 hp hstop .chamber,h i p h3 hp hstop .layer⟩

end Sarkozy.RecordInduction.MiddleRoot
