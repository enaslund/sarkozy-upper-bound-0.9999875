module

public import Supplement.SelectedMiddleRootTiltSchur

/-! Residual layer estimates reduced to the two active component kernels and
the centered row of the single-component term. Both collision kernels are
covered by the proven physical Schur estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed

open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings Sarkozy.PartV
open Triangles Prices
variable {p : ℕ} [Fact p.Prime]

/-- The score term of the double-component kernel uses four distinct labels.
The unweighted component product is retained on every input. -/
noncomputable def strictTwo (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) : ℝ :=
  let a := labels j x
  let b := labels j y
  (phiEven x y-1)*(phiOdd x y-1)*(1+
    if a.1≠a.2 ∧ b.1≠b.2 ∧ ¬hits (selectedPins j) x y then tiltFactor u j x y-1 else 0)

private theorem good_pair (j : Fin 3) {x : Chart (ZMod p)} (hx : good x) : (labels j x).1≠(labels j x).2 :=
  fun h => (by decide +kernel : ∀ k : Fin 3,slot k.val≠slot (k.val+3)) j
    (((mem_injLabellings_iff_feasible _ _).1 hx).1 _ (mem_univ _) _ (mem_univ _) h)

private theorem strict_on_good (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) (hx : good x) (hy : good y) :
    twoComponents u j x y=strictTwo u j x y := by
  by_cases hh : hits (selectedPins j) x y <;> simp [twoComponents,strictTwo,good_pair j hx,good_pair j hy,hh]

noncomputable def onePrice (u q r : ℝ) : ℝ := 2*lead Layer.kappa (Layer.dMu q) r*(1+2*u*r+u^2)*r
noncomputable def twoPrice (u q r : ℝ) : ℝ := nn u r Layer.kappa (Layer.dMu q)*q
noncomputable def oneRowPrice (u q r : ℝ) : ℝ :=
  (inputCorrection u q r + 910*u^2 + 2*(1+u^2)*b (Layer.dMu q)*(1/Layer.hm q))*q/Layer.hm q

/-- The component tests still to be established analytically. The first two
are bilinear estimates on the independent triangle product, before restricting
the half. The last concerns the centered row of the single-component term. -/
structure ComponentEstimates (i : Fin 6) (p : ℕ) [Fact p.Prime] : Prop where
  one : ∀ (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3) (f g : Chart (ZMod p) → ℝ),
    let μ := softLaw (L21.cut.half_nonempty hn)
    let u : ℝ := coefficient i
    |kernelForm μ μ (oneComponent u j) f g| ≤ onePrice u (1/p) (1/Real.sqrt p)*nrm μ f*nrm μ g
  two : ∀ (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3) (f g : Chart (ZMod p) → ℝ),
    let μ := softLaw (L21.cut.half_nonempty hn)
    let u : ℝ := coefficient i
    |kernelForm μ μ (strictTwo u j) f g| ≤ twoPrice u (1/p) (1/Real.sqrt p)*nrm μ f*nrm μ g
  oneRow : ∀ (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3) (f : Chart (ZMod p) → ℝ),
    let ν := L21.cut.halfLaw hn
    let u : ℝ := coefficient i
    ν.expect f=0 → |kernelForm ν ν (oneComponent u j) f (fun _=>1)| ≤ oneRowPrice u (1/p) (1/Real.sqrt p)*nrm ν f

private theorem supported (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (x : Chart (ZMod p))
    (h : (L21.cut.halfLaw hn).weight x≠0) : good x := by
  by_contra! hx
  exact h (by change (if good x then _ else 0)=0; rw [ite_eq_right hx])

private theorem transfer (hp : 2^30≤p) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (K L : Chart (ZMod p) → Chart (ZMod p) → ℝ) (hLK : ∀ x y,good x → good y → L x y=K x y) {c : ℝ}
    (h : ∀ f g,let μ := softLaw (L21.cut.half_nonempty hn);
      |kernelForm μ μ K f g|≤c*nrm μ f*nrm μ g) (f g : Chart (ZMod p) → ℝ) :
    let ν := L21.cut.halfLaw hn
    |kernelForm ν ν L f g|≤c/Layer.hm (1/p)*nrm ν f*nrm ν g := by
  let μ := softLaw (L21.cut.half_nonempty hn)
  let ν := L21.cut.halfLaw hn
  obtain ⟨hP,hν,hgate⟩ := physical_half (by omega : 9<p) hn
  have hh := h (fun _=>1) (fun _=>1)
  simp only [nrm_one,mul_one] at hh
  have hc := (abs_nonneg _).trans hh
  have ht := restriction_full μ μ good good hP hP K h f g
  rw [Real.sqrt_mul_self hP.le,←hν] at ht
  have hq := (Layer.qr_of_ge (show (2:ℝ)^30≤p by exact_mod_cast hp)).2.1
  have hf := PartV.CoherentDictionary.kernelForm_congr_support ν L K (fun x y a b => hLK x y (supported hn x a) (supported hn y b)) f g
  exact (congrArg abs hf).le.trans (ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hc (Layer.hm_pos hq) hgate) (nrm_nonneg ν f)) (nrm_nonneg ν g)))

/-- The form of the averaged physical expansion, with absolute values taken
only after the actual signed kernels are identified. -/
private theorem average_bounds (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (u : ℚ) (f g : Chart (ZMod p) → ℝ) (C₁ C₂ Cs Cc : ℝ)
    (h : ∀ j, let ν := L21.cut.halfLaw hn;
      |kernelForm ν ν (oneComponent u j) f g|≤C₁ ∧ |kernelForm ν ν (twoComponents u j) f g|≤C₂ ∧
      |kernelForm ν ν (selectedDeletion u j) f g|≤Cs ∧ |kernelForm ν ν (otherDeletion u j) f g|≤Cc) :
    |kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (remainder u) f g|≤C₁+C₂+Cs+Cc := by
  let ν := L21.cut.halfLaw hn
  let V (j : Fin 3) (x y : Chart (ZMod p)) := oneComponent u j x y+twoComponents u j x y-
    selectedDeletion u j x y-otherDeletion u j x y
  let K (x y : Chart (ZMod p)) := (1/3:ℝ)*(V 0 x y+V 1 x y+V 2 x y)
  have he := PartV.CoherentDictionary.kernelForm_congr_support ν (remainder u) K (fun x y hx _ => by
    simpa only [K,V,Fin.sum_univ_three] using physical_resummation h3 x y (supported hn x hx) u) f g
  have hin (j : Fin 3) : |kernelForm ν ν (V j) f g| ≤ C₁+C₂+Cs+Cc := by
    have hf : kernelForm ν ν (V j) f g = kernelForm ν ν (oneComponent u j) f g+kernelForm ν ν (twoComponents u j) f g-
        kernelForm ν ν (selectedDeletion u j) f g-kernelForm ν ν (otherDeletion u j) f g := by
      simp only [V,kernelForm,LinearMap.mk₂_apply,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hf]
    obtain ⟨h₁,h₂,hs,hc⟩ := h j
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h₁ h₂)) hs)) hc)
  rw [he,show K = fun x y => (1/3:ℝ)*(V 0 x y+V 1 x y+V 2 x y) from rfl,kernelForm_smul,
    Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  have hh := (abs_add_le (kernelForm ν ν (V 0) f g+kernelForm ν ν (V 1) f g) (kernelForm ν ν (V 2) f g)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hin 0) (hin 1))) (hin 2))
  linarith only [hh]

/-- This is the comparison between the actual component analysis and the
selected signed operator prices. No bound on a collision kernel is a premise. -/
theorem residualEstimates_of_components (i : Fin 6) (hp : pieceStart (piece i)≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (H : ComponentEstimates i p) : ResidualEstimates i p := by
  apply Prices.residualEstimates_of_paper i hp
  intro hn f
  let u := coefficient i
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let d := Layer.dMu q
  let a := Layer.hm q
  let ν := L21.cut.halfLaw hn
  obtain ⟨hu,_,hx⟩ := individual_parameters _ (selected_root i)
  have hp30 := hx.trans hp
  have hu0 : 0≤(u:ℝ) := by dsimp only [u]; exact_mod_cast hu
  have hqr : q=r^2 := (Layer.qr_of_ge (show (2:ℝ)^30≤p by exact_mod_cast hp30)).2.2.2.2
  have hones (j : Fin 3) (g : Chart (ZMod p) → ℝ) :
      |kernelForm ν ν (oneComponent u j) f g| ≤ onePrice u q r/a*nrm ν f*nrm ν g :=
    transfer hp30 hn _ _ (fun _ _ _ _ => rfl) (H.one hn j) f g
  have htwos (j : Fin 3) (g : Chart (ZMod p) → ℝ) :
      |kernelForm ν ν (twoComponents u j) f g| ≤ twoPrice u q r/a*nrm ν f*nrm ν g :=
    transfer hp30 hn _ _ (strict_on_good u j) (H.two hn j) f g
  have hdeleted (j : Fin 3) (g : Chart (ZMod p) → ℝ) := deletion_forms hp30 h3 w hn j u hu0 f g
  constructor
  · have h := average_bounds h3 hn u f f _ _ _ _ (fun j => ⟨hones j f,htwos j f,(hdeleted j f).1,(hdeleted j f).2⟩)
    apply h.trans_eq
    change onePrice u q r/a*nrm ν f*nrm ν f + twoPrice u q r/a*nrm ν f*nrm ν f +
      sc (u:ℝ) q r d*q/a*nrm ν f*nrm ν f + cr (u:ℝ) q r d*q/a*nrm ν f*nrm ν f =
      op (u:ℝ) q r Layer.kappa d (1/a)*r*nrm ν f^2
    unfold onePrice twoPrice op total
    change 2*lead Layer.kappa d r*(1+2*(u:ℝ)*r+(u:ℝ)^2)*r/a*nrm ν f*nrm ν f +
      nn (u:ℝ) r Layer.kappa d*q/a*nrm ν f*nrm ν f + _ + _ = _
    rw [hqr]; ring
  · intro hf
    have ht (j : Fin 3) := htwos j (fun _=>1)
    have hd (j : Fin 3) := hdeleted j (fun _=>1)
    simp only [nrm_one,mul_one] at ht hd
    have h := average_bounds h3 hn u f (fun _=>1) _ _ _ _ (fun j => ⟨H.oneRow hn j f hf,ht j,(hd j).1,(hd j).2⟩)
    apply h.trans_eq
    change oneRowPrice u q r*nrm ν f+twoPrice u q r/a*nrm ν f+
      sc (u:ℝ) q r d*q/a*nrm ν f + cr (u:ℝ) q r d*q/a*nrm ν f =
      row (u:ℝ) q r Layer.kappa d (1/a)*q*nrm ν f
    unfold oneRowPrice twoPrice row total
    change (inputCorrection (u:ℝ) q r+910*(u:ℝ)^2+2*(1+(u:ℝ)^2)*b d*(1/a))*q/a*nrm ν f+
      nn (u:ℝ) r Layer.kappa d*q/a*nrm ν f+_+_ = _
    ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

/-- The chamber caps, the final coherent layer, and the component estimates
for the six individual-square laws suffice for all two-layer records. -/
structure ComponentTwoLayerEstimates : Prop where
  chamber : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart i≤p → p<pieceStop i → AtPrime i .chamber p
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (Tilt.Resummed.piece j)≤p →
    p<pieceStop (Tilt.Resummed.piece j) → Tilt.Resummed.ComponentEstimates j p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem refinedTwoLayerEstimates_of_components (w : Target.Weil) (h : ComponentTwoLayerEstimates) :
    RefinedTwoLayerEstimates where
  chamber := h.chamber
  coherent := h.coherent
  individual := fun j p _ h3 hp hs => Tilt.Resummed.residualEstimates_of_components j hp h3
    (Labellings.weilBound_of_target w p (by omega)) (h.individual j p h3 hp hs)

end Sarkozy.RecordInduction.MiddleRoot

