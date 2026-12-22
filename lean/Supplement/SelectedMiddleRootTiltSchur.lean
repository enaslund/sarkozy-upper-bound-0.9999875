module

public import Supplement.SelectedMiddleRootTiltSelectedPins
public import Supplement.SelectedMiddleRootTiltPrices
public import Sarkozy.UpperReference.UpperStars

/-! Schur compression of both resummed collision deletions to the actual
induced L21 half. This estimates their bilinear forms, including centered rows. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap
variable {p : ℕ} [Fact p.Prime]

theorem phi_symmetric (h3 : p%4=3) (x y : Config (ZMod p)) : phi x y=phi y x := by
  let a : Fin 3 → Fin 3 → ℝ := fun i j => chi (y j-x i)
  have rev (i j : Fin 3) : chi (x i-y j) = -a i j := chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) _ _
  unfold phi column
  simp only [Fin.prod_univ_three,rev]
  change (1+a 2 0)*(1-a 1 0)*((1+a 0 1)*(1-a 2 1))*((1+a 1 2)*(1-a 0 2)) =
    (1+-a 0 2)*(1- -a 0 1)*((1+-a 1 0)*(1- -a 1 2))*((1+-a 2 1)*(1- -a 2 0))
  ring

private theorem symmetric_pins : ∀ j : Fin 3, ∀ e : L21.Edge,
    (e.swap ∈ selectedPins j ↔ e ∈ selectedPins j) ∧ (e.swap ∈ otherPins j ↔ e ∈ otherPins j) := by decide +kernel

omit [Fact p.Prime] in
private theorem hits_comm (S : Finset L21.Edge) (h : ∀ e : L21.Edge,e.swap∈S ↔ e∈S)
    (x y : Chart (ZMod p)) : hits S x y ↔ hits S y x := by
  constructor <;> rintro ⟨e,he,hh⟩ <;> exact ⟨e.swap,(h e).2 he,hh.symm⟩

theorem deletions_symmetric (h3 : p%4=3) (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) :
    selectedDeletion u j x y = selectedDeletion u j y x ∧ otherDeletion u j x y=otherDeletion u j y x := by
  have hp : SpectralD.Cx.prodKer L21.cut x y = SpectralD.Cx.prodKer L21.cut y x := by
    rw [product_components h3,product_components h3,phi_symmetric h3 (charts x).1 (charts y).1,
      phi_symmetric h3 (charts x).2 (charts y).2]
  have ht : tiltFactor u j x y=tiltFactor u j y x := by
    unfold tiltFactor score; rw [pairScore_comm]
  have he : phiEven x y=phiEven y x := phi_symmetric h3 _ _
  have ho : phiOdd x y=phiOdd y x := phi_symmetric h3 _ _
  have h₁ := hits_comm (selectedPins j) (fun e => (symmetric_pins j e).1) x y
  have h₂ := hits_comm (otherPins j) (fun e => (symmetric_pins j e).2) x y
  unfold selectedDeletion otherDeletion removed
  simp only [h₁,h₂,hp,ht,he,ho,and_self]

private theorem mixed_schur {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : X → X → ℝ)
    (hs : ∀ x y,K x y=K y x) {C : ℝ} (hC : 0≤C) (hr : ∀ x,μ.expect (fun y => |K x y|) ≤ C)
    (f g : X → ℝ) : |kernelForm μ μ K f g| ≤ C*nrm μ f*nrm μ g := by
  let M (x y : X) := |K x y|
  have hc (y : X) : μ.expect (fun x => M x y) ≤ C := by
    have e (x : X) : M x y=M y x := congrArg abs (hs x y)
    simpa only [e] using hr y
  have hd := UpperReference.UpperStars.schur_kernel μ μ M (fun _ _ => abs_nonneg _) hr hc
    (fun x => |f x|) (fun y => |g y|)
  have norm_abs (a : X → ℝ) : nrm μ (fun x => |a x|)=nrm μ a := by
    unfold nrm ip
    congr 1; exact μ.expect_congr fun x => by simp only [←sq,sq_abs]
  rw [Real.sqrt_mul_self hC,norm_abs,norm_abs] at hd
  have e : kernelForm μ μ K f g = μ.expect (fun x => μ.expect (fun y => f x*(K x y*g y))) := by
    rw [kernelForm_apply]; simp only [FiniteLaw.expect_const_mul]
  rw [e]
  apply (μ.abs_expect_le _).trans
  refine (μ.expect_mono (fun x => (μ.abs_expect_le _).trans_eq ?_)).trans ((le_abs_self _).trans hd)
  apply μ.expect_congr; intro y; simp only [abs_mul,M]; ring

/-- A symmetric deletion with a raw row bound on good configurations costs a
single conditioning factor in the induced bilinear form. -/
theorem schur_on_half (hp30 : 2^30≤p) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (K : Chart (ZMod p) → Chart (ZMod p) → ℝ) (hs : ∀ x y,K x y=K y x) {C : ℝ}
    (hr : ∀ x,good x → (softLaw (L21.cut.half_nonempty hn)).expect (fun y => if good y then |K x y| else 0) ≤ C)
    (f g : Chart (ZMod p) → ℝ) :
    let ν := L21.cut.halfLaw hn
    |kernelForm ν ν K f g| ≤ C/Layer.hm (1/(p:ℝ))*nrm ν f*nrm ν g := by
  let ν := L21.cut.halfLaw hn
  let μ := softLaw (L21.cut.half_nonempty hn)
  let M (x y : Chart (ZMod p)) := if good x ∧ good y then K x y else 0
  have hcond := physical_half (by omega : 9<p) hn
  obtain ⟨hP,hν,hPh⟩ := hcond
  obtain ⟨x₀,hx₀⟩ := L21.cut.half_nonempty hn
  have hC : 0≤C := (μ.expect_nonneg (fun y => by split <;> first | exact abs_nonneg _ | rfl)).trans (hr x₀ hx₀)
  have hM (x y : Chart (ZMod p)) : M x y = M y x := by
    by_cases hx : good x <;> by_cases hy : good y <;> simp [M,hx,hy,hs x y]
  have hrow (x : Chart (ZMod p)) : μ.expect (fun y => |M x y|) ≤ C := by
    by_cases hx : good x
    · have eid (y : Chart (ZMod p)) : |M x y|=(if good y then |K x y| else 0) := by
        by_cases hy : good y <;> simp [M,hx,hy]
      simpa only [eid] using (show μ.expect (fun y => if good y then |K x y| else 0) ≤ C from hr x hx)
    · simp only [M,hx,false_and,↓reduceIte,abs_zero,FiniteLaw.expect_const]; exact hC
  have h := restriction_full μ μ good good hP hP M (mixed_schur μ M hM hC hrow) f g
  rw [Real.sqrt_mul_self hP.le,←hν] at h
  have on (x : Chart (ZMod p)) (hx : ν.weight x≠0) : good x := by
    by_contra hg
    exact hx (by change (if good x then _ else 0)=0; rw [ite_eq_right hg])
  have eqf := PartV.CoherentDictionary.kernelForm_congr_support ν K M
    (fun x y hx hy => (ite_eq_left ⟨on x hx,on y hy⟩).symm) f g
  have hq := (Layer.qr_of_ge (show (2:ℝ)^30≤p by exact_mod_cast hp30)).2.1
  calc |kernelForm ν ν K f g| = |kernelForm ν ν M f g| := congrArg abs eqf
       _ ≤ _ := h
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
         (div_le_div_of_nonneg_left hC (Layer.hm_pos hq) hPh) (nrm_nonneg _ _)) (nrm_nonneg _ _)

/-- Absolute bilinear bounds for the complete selected and ordinary deletions,
with the single conditioning factor of the physical measure. -/
theorem deletion_forms (hp : 2^30 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3) (u : ℝ) (hu : 0≤u)
    (f g : Chart (ZMod p) → ℝ) :
    let ν := L21.cut.halfLaw hn
    let q := 1/(p:ℝ)
    let r := 1/Real.sqrt (p:ℝ)
    |kernelForm ν ν (selectedDeletion u j) f g| ≤
      Resummed.Prices.sc u q r (Layer.dMu q)*q/Layer.hm q*nrm ν f*nrm ν g ∧
    |kernelForm ν ν (otherDeletion u j) f g| ≤
      Resummed.Prices.cr u q r (Layer.dMu q)*q/Layer.hm q*nrm ν f*nrm ν g := by
  let nh := L21.cut.half_nonempty hn
  let μ := softLaw nh
  constructor
  · apply schur_on_half hp hn _ (fun x y => (deletions_symmetric h3 u j x y).1)
    intro x hx
    calc _ ≤ μ.expect (fun y => |selectedDeletion u j x y|) := by
           apply μ.expect_mono; intro y; split <;> first | exact le_refl _ | exact abs_nonneg _
         _ ≤ _ := selected_deletion_row h3 nh x hx j u hu
  · apply schur_on_half hp hn _ (fun x y => (deletions_symmetric h3 u j x y).2)
    intro x hx
    have eqn (y : Chart (ZMod p)) :
        (if good y then |otherDeletion u j x y| else 0) =
        (if good y ∧ ¬hits (selectedPins j) x y then removed (otherPins j) x y*tiltFactor u j x y else 0) := by
      have hpos : 0≤removed (otherPins j) x y := by
        unfold removed; split
        · rw [product_components h3]; exact mul_nonneg (phi_nonneg _ _) (phi_nonneg _ _)
        · rfl
      have hW : 0≤tiltFactor u j x y := sq_nonneg _
      by_cases hy : good y <;> by_cases hs : hits (selectedPins j) x y <;>
        simp [otherDeletion,hy,hs,abs_of_nonneg (mul_nonneg hpos hW)]
    simp only [eqn]
    have he := weighted_other_row h3 w nh x hx j u hu
    dsimp only at he
    refine he.trans_eq ?_
    unfold Resummed.Prices.cr Resummed.Prices.rawWeight Resummed.Prices.selected
      Resummed.Prices.mPhi Layer.Ccr Layer.MPhi Layer.FU Layer.BH
    ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
