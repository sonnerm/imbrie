import imbrie.QPBXEncFBits
import imbrie.QPBXEncFChk
import imbrie.QPBXEncFPort
import imbrie.QPBXEncG
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF

/-! # QPEncL1Hull · rule 2 along a charge-free guide: the hull bound, and the `cexP` window

Round 1 of `QA_ROADMAP.md`, item 2 (truth checks of L1 for rule 2); log `QP_ENCL1_log.md`.
No existing file is edited.

A guide with no charges (`NoCh g`: `chI = chO = ∅`; the default guide is one) emits no leaf port,
no `conj` port and no jump, under rule 1 and rule 2 alike. Only the residual ports of the labelled
slots remain, each at most the hull of its slot. Hence

* `winL_flF2_noCh`: the pass-1 window along such a guide is at most `2 · labHull τ`;
* `labF2_le_labHull`: `labF2 τ ≤ 2 · labHull τ` for EVERY labelled term. Rule 2 is never worse
  than the hull functional of the two-pass encoder (`QPBXLab.winL_flO_le`). In particular a term all
  of whose labelled slots are windows of shells paid by `termMassF` (fresh or terminal, interval
  windows) satisfies L1 with `Ce = 2`, `Cb = 0`, whatever its connector nesting (the risk R2 of
  `BX_workorder11_enccf.md` §7: the jump of a connector can always be taken empty);
* `labF2_cexP_le`: on the port-count exhibit `QPBXEncFPort.cexP m` the rule-2 window is at most
  `2 m` (`labHull = m`), with `cpF2 = 0` (`QPBXEncGOps.cpF2_cexP`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Code QPBXT
open QPBXEncF QPBXEncG

namespace QPEncL1

variable {L : ℕ}

/-! ## 1. Small window facts -/

theorem hullLen_mono {A B : Finset ℤ} (h : A ⊆ B) : QPBXFlow.hullLen A ≤ QPBXFlow.hullLen B := by
  have := QPBXFlow.winF_portOf_le 0 h
  rwa [QPBXEncF.winF_portOf] at this

theorem hullLen_empty : QPBXFlow.hullLen (∅ : Finset ℤ) = 0 := by
  simp [QPBXFlow.hullLen]

theorem portsG_empty (c : ℤ) (A : Finset ℤ) : portsG c A ∅ = [] := by
  simp [portsG, grp]

theorem winL_portOf_empty (c : ℤ) : QPBXFlow.winL [portOf c ∅] = 0 := by
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXEncF.winF_portOf, hullLen_empty]

/-- **A slot costs at most twice its hull plus its child.** -/
theorem slotF_le (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (X : ℕ) (h : ∀ c r, QPBXFlow.winL (inner c r).1 ≤ X) :
    QPBXFlow.winL (slotF o c r W T T' inner rows).1 ≤ 2 * QPBXFlow.hullLen W + X := by
  obtain ⟨h1, -⟩ := QPBXEncFChk.slotF_eq o c r W T T' inner rows
  rw [h1]
  have a1 := hullLen_mono (QPBXFlow.chargeOf_sub r W (if o then T' else T))
  have a2 := hullLen_mono (QPBXFlow.chargeOf_sub
    (inner (if h : W.Nonempty then W.min' h else c)
      (flipSet r (chargeOf r W (if o then T' else T)))).2.2 W (if o then T else T'))
  have a3 := h (if h : W.Nonempty then W.min' h else c)
    (flipSet r (chargeOf r W (if o then T' else T)))
  omega

/-- A unary node with no charge is its slot (rule 2). -/
theorem winL_unF2_noCh (k : UKind L) (U R : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (X : ℕ)
    (h : ∀ r, QPBXFlow.winL (slot r).1 ≤ X) :
    QPBXFlow.winL (unF2 k U R ∅ ∅ c r slot).1 ≤ X := by
  cases k with
  | conj T =>
      unfold unF2 conjF2
      simp only [Finset.empty_inter, portsG_empty, List.nil_append, List.append_nil]
      exact h _
  | _ => exact h r

/-! ## 2. The hull bound along a charge-free guide -/

/-- A guide with no charges. -/
def NoCh (g : Gd) : Prop := (∀ p, g.chI p = ∅) ∧ ∀ p, g.chO p = ∅

theorem noCh_default : NoCh (default : Gd) := ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Rule 2 along a charge-free guide costs at most twice the label hull**, from every position,
cursor and running label. -/
theorem winL_flF2_noCh (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) (hg : NoCh g) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (flF2 plusAt val keep U g τ pos c r).1 ≤ 2 * QPBXFlow.labHull τ
  | .opq e, pos, c, r => by
      rw [flF2]
      simp only [hg.1 pos, Finset.empty_inter]
      rw [winL_portOf_empty]
      exact Nat.zero_le _
  | .un k S z z' a, pos, c, r => by
      rw [flF2, QPBXFlow.labHull, hg.1 pos, hg.2 pos]
      refine (winL_unF2_noCh k U _ c r _ (2 * QPBXFlow.hullLen (img S) + 2 * QPBXFlow.labHull a)
        fun r0 => slotF_le _ _ _ _ _ _ _ _ _
          fun c' r' => winL_flF2_noCh plusAt val keep U g hg a _ c' r').trans ?_
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF2_word, QPBXFlow.labHull]
      simp only
      rw [QPBXFlow.winL_append, QPBXEncF.winL_hdrF, zero_add]
      set B : Fin (m + 1) → ℕ := fun j =>
        Fin.cases (motive := fun _ => ℕ)
          (2 * QPBXFlow.hullLen (img S0) + 2 * QPBXFlow.labHull a0)
          (fun k => 2 * QPBXFlow.hullLen (img (S k)) + 2 * QPBXFlow.labHull (as k)) j with hB
      have hfac : ∀ (j : Fin (m + 1)) (c' : ℤ) (r' : ℤ → Bool),
          QPBXFlow.winL (facW2 plusAt val keep U g pos S0 z0 z0' a0 S z z' as j c' r').1 ≤ B j := by
        intro j c' r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [facW2, hB, Fin.cases_zero]
          exact slotF_le _ _ _ _ _ _ _ _ _
            fun c'' r'' => winL_flF2_noCh plusAt val keep U g hg a0 _ c'' r''
        · simp only [facW2, hB, Fin.cases_succ, hg.1, Finset.empty_sdiff, Finset.empty_inter]
          unfold collF
          simp only
          rw [QPBXFlow.winL_append, QPBXFlow.winL_append, winL_portOf_empty, zero_add, add_zero]
          exact slotF_le _ _ _ _ _ _ _ _ _
            fun c'' r'' => winL_flF2_noCh plusAt val keep U g hg (as k) _ c'' r''
      refine (QPBXLab.winL_spineO_le _ B hfac _ _ c r).trans ?_
      rw [((QPBXEncFBits.topoF_perm _ _).map B).sum_eq, ← Fin.sum_univ_def, Fin.sum_univ_succ]
      simp only [hB, Fin.cases_zero, Fin.cases_succ]
      have h2 : ∑ k : Fin m, (2 * QPBXFlow.hullLen (img (S k)) + 2 * QPBXFlow.labHull (as k)) =
          2 * ∑ k : Fin m, (QPBXFlow.hullLen (img (S k)) + QPBXFlow.labHull (as k)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      omega

/-- **`labF2 ≤ 2 · labHull` for every labelled term** (the default guide). -/
theorem labF2_le_labHull (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (τ : LEx L) : labF2 plusAt val keep q τ ≤ 2 * QPBXFlow.labHull τ :=
  (labF2_le_costF2 plusAt val keep q τ default).trans
    (winL_flF2_noCh plusAt val keep (usubF τ) default noCh_default τ [] q _)

/-! ## 3. The `cexP` window under rule 2 -/

theorem labHull_cexP (m : ℕ) : QPBXFlow.labHull (QPBXEncFPort.cexP m) = m := by
  unfold QPBXEncFPort.cexP
  simp [QPBXFlow.labHull, img, QPBXFlow.hullLen]

/-- **The window of rule 2 on `cexP m` is at most `2 m`** (rule 1: `portF ≥ 2 m²` ports; rule 2:
no `conj` port, `QPBXEncGOps.cpF2_cexP`, and at most two one-site residual ports per colleague). -/
theorem labF2_cexP_le (m : ℕ) (plusAt : ℕ → Config (2 * m)) (val : KRow → ℝ)
    (keep : SInfo (2 * m) → KRow → Bool) (q : ℤ) :
    labF2 plusAt val keep q (QPBXEncFPort.cexP m) ≤ 2 * m := by
  have := labF2_le_labHull plusAt val keep q (QPBXEncFPort.cexP m)
  rwa [labHull_cexP] at this

end QPEncL1
