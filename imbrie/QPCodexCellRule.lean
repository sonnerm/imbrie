import imbrie.QPBXEncG
import imbrie.QPBXEncFChkFix
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF

/-! # The cell rule at rotation nodes
Michael's third keep rule (decision 410e19d) selects connected runs of the union
of the new physical cells. A selected run can include unchanged control sites.
The original encoder writes only changeable, tracked sites and still groups
its ports by `ndS T`. The two run counts are studied in the companion module. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXEncF QPBXEncG QPBXEncFChk

namespace QPCodex.CellRule
variable {L : ℕ}

/-- The union of new table cells at each position of the shadow term. -/
abbrev Cells (L : ℕ) := List ℕ → Finset (Fin L)

/-- Physical sites in an integer-coordinate reach. -/
def sites (L : ℕ) (R : Finset ℤ) : Finset (Fin L) :=
  Finset.univ.filter fun x => (x.val : ℤ) ∈ R

/-- All sites in each maximal consecutive run of `N` that meets `R`. -/
def keptSites (N : Finset (Fin L)) (R : Finset ℤ) : Finset ℤ :=
  img (runsMeet N (sites L R))

/-- The mask also respects the original guide's tracked and changeable sites. -/
def mask (T : Op L) (N : Finset (Fin L)) (U R : Finset ℤ) : Finset ℤ :=
  (U ∩ ndS T) ∩ keptSites N R

/-- Tracked changeable sites outside the selected runs at a rotation. -/
def dropped (N : Finset (Fin L)) (U : Finset ℤ) : LEx L → Finset ℤ
  | .un (.conj T) S _ _ a => (U ∩ ndS T) \ keptSites N (img S ∪ reachF U a)
  | _ => ∅

private theorem restrict_charge (T : Op L) (N : Finset (Fin L)) (U R ch : Finset ℤ) :
    (ch \ ((U ∩ ndS T) \ keptSites N R)) ∩ (U ∩ ndS T) = ch ∩ mask T N U R := by
  ext x
  simp only [mask, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- The original two rotation ports use the cell mask on each side. -/
def unF3 (k : UKind L) (N : Finset (Fin L)) (U R chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) : List Flow × List Flow × (ℤ → Bool) :=
  match k with
  | .conj T =>
      let a := chI ∩ mask T N U R
      let b := chO ∩ mask T N U R
      let x := slot (flipSet r a)
      let enter := portsG c (ndS T) a
      let leave := portsG c (ndS T) b
      (enter ++ x.1 ++ leave, enter ++ x.2.1 ++ leave, flipSet x.2.2 b)
  | _ => slot r

section Enc

/-- Encode both passes recursively. A colleague jump shares its child's guide position. -/
def flF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (U : Finset ℤ)
    (g : Gd) : LEx L → List ℕ → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)
  | .opq e, pos, c, r =>
      let ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e))
      ([portOf c ch], [portOf c ch], flipSet r ch)
  | .un k S z z' a, pos, c, r =>
      unF3 k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r fun r0 =>
        slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
      let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
        Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF3 cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩ (img (S k) ∪ usubF (as k))) c' r'
            (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
          j
      let anc : Fin (m + 1) → ℤ := fun j =>
        Fin.cases
          (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
          (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) j
      let rch : Fin (m + 1) → Finset ℤ := fun j =>
        Fin.cases (img S0 ∪ reachF U a0) (fun k => img (S k) ∪ reachF U (as k)) j
      let e : Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
        decide (j ≠ j') && decide (rch j ∩ rch j').Nonempty &&
          pbF (fun i => g.side (pos ++ [i])) j.val j'.val
      let sp := QPBXLab.spineO fac anc (topoF e anc) c r
      (hdrF g pos m ++ sp.1, hdrF g pos m ++ sp.2.1, sp.2.2)

/-- The window of pass 1 along a guide (rule 3). -/
def costF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) (g : Gd) : ℕ :=
  QPBXFlow.winL (flF3 cells plusAt val keep (usubF τ) g τ [] q fun _ => false).1

theorem costF3_ex (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : ∃ k, ∃ g : Gd, costF3 cells plusAt val keep q τ g = k :=
  ⟨_, default, rfl⟩

/-- **The label functional of rule 3**: the least window of pass 1 over all guides. -/
def labF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : ℕ :=
  Nat.find (costF3_ex cells plusAt val keep q τ)

/-- The canonical guide of rule 3. -/
def gOpt3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : Gd :=
  Classical.choose (Nat.find_spec (costF3_ex cells plusAt val keep q τ))

theorem costF3_gOpt3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (τ : LEx L) :
    costF3 cells plusAt val keep q τ (gOpt3 cells plusAt val keep q τ) = labF3 cells plusAt val keep q τ :=
  Classical.choose_spec (Nat.find_spec (costF3_ex cells plusAt val keep q τ))

/-- **`labF3` is at most the window of any guide.** -/
theorem labF3_le_costF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (τ : LEx L) (g : Gd) : labF3 cells plusAt val keep q τ ≤ costF3 cells plusAt val keep q τ g :=
  Nat.find_min' (costF3_ex cells plusAt val keep q τ) ⟨g, rfl⟩

/-- **The rule-3 code of a labeled monomial**: pass 1, then pass 2 reversed, along `gOpt3`. -/
def toTermF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L) : Term :=
  ⟨.node 0 .word
      ((flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q fun _ => false).1 ++
        QPBXLab.revL
          (flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q fun _ => false).2.1) [],
    piv⟩

end Enc

section Eq

private def dropAt3 (cells : Cells L) (U : Finset ℤ) (τ : LEx L) (p : List ℕ) : Finset ℤ :=
  ((atP τ p).map (dropped (cells p) U)).getD ∅

private theorem dropAt3_of (cells : Cells L) (U : Finset ℤ) {τ a : LEx L} {p : List ℕ}
    (h : atP τ p = some a) : dropAt3 cells U τ p = dropped (cells p) U a := by
  simp [dropAt3, h]

/-- **The restricted guide**: at every position of `τ0`, the charges minus the sites the node there
drops. -/
def restrictGuide (cells : Cells L) (U : Finset ℤ) (τ0 : LEx L) (g : Gd) : Gd :=
  ⟨g.ori, g.side, fun p => g.chI p \ dropAt3 cells U τ0 p, fun p => g.chO p \ dropAt3 cells U τ0 p⟩

variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- The factors of a word under rule 3. -/
def facW3 (cells : Cells L) (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) :=
  fun j =>
    Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF3 cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩ (img (S k) ∪ usubF (as k))) c' r'
        (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
      j

theorem flF3_word (cells : Cells L) (U : Finset ℤ) (g : Gd) (c0 : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    flF3 cells plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO (facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)) c r).1,
        hdrF g pos m ++ (QPBXLab.spineO (facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.1,
        (QPBXLab.spineO (facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.2) := by
  rw [flF3]
  rfl

/-- **Rule 3 is rule 1 along the restricted guide** (at every subterm of `τ0`). -/
theorem flF3_eq_sub (cells : Cells L) (U : Finset ℤ) (g : Gd) (τ0 : LEx L) :
    ∀ (a : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool), atP τ0 pos = some a →
      flF3 cells plusAt val keep U g a pos c r = flF plusAt val keep U (restrictGuide cells U τ0 g) a pos c r
  | .opq e, pos, c, r, h => by
      have hd : dropAt3 cells U τ0 pos = ∅ := by rw [dropAt3_of cells U h]; rfl
      rw [flF3, flF]
      simp only [restrictGuide, hd, Finset.sdiff_empty]
  | .un k S z z' a, pos, c, r, h => by
      have ha : atP τ0 (pos ++ [0]) = some a := by
        rw [atP_append pos τ0 _ [0] h]; simp only [atP, atP_nil]
      have ih : (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r') =
          (fun c' r' => flF plusAt val keep U (restrictGuide cells U τ0 g) a (pos ++ [0]) c' r') :=
        funext fun c' => funext fun r' => flF3_eq_sub cells U g τ0 a (pos ++ [0]) c' r' ha
      have hd : dropAt3 cells U τ0 pos = dropped (cells pos) U (.un k S z z' a) := dropAt3_of cells U h
      rw [flF3, flF, ih]
      cases k with
      | conj T =>
          simp only [unF3, unF, conjF, restrictGuide, hd, dropped, restrict_charge]
      | pinch => rfl
      | offd => rfl
      | note m => rfl
      | shell σ c0 κ n cs => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r, h => by
      have hfac : facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as =
          QPBXEncFInj.facW plusAt val keep U (restrictGuide cells U τ0 g) pos S0 z0 z0' a0 S z z' as := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · have ha : atP τ0 (pos ++ [0]) = some a0 := by
            rw [atP_append pos τ0 _ [0] h]; simp only [atP, atP_nil]
          have ih : (fun c'' r'' => flF3 cells plusAt val keep U g a0 (pos ++ [0]) c'' r'') =
              (fun c'' r'' => flF plusAt val keep U (restrictGuide cells U τ0 g) a0 (pos ++ [0]) c'' r'') :=
            funext fun c'' => funext fun r'' => flF3_eq_sub cells U g τ0 a0 (pos ++ [0]) c'' r'' ha
          simp only [facW3, QPBXEncFInj.facW, Fin.cases_zero, ih]
          rfl
        · have ha : atP τ0 (pos ++ [k.val + 1]) = some (as k) := by
            rw [atP_append pos τ0 _ [k.val + 1] h]
            simp [atP, k.isLt]
          have ih : (fun c'' r'' => flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'') =
              (fun c'' r'' => flF plusAt val keep U (restrictGuide cells U τ0 g) (as k) (pos ++ [k.val + 1]) c'' r'') :=
            funext fun c'' => funext fun r'' =>
              flF3_eq_sub cells U g τ0 (as k) (pos ++ [k.val + 1]) c'' r'' ha
          have hd : dropAt3 cells U τ0 (pos ++ [k.val + 1]) = dropped (cells (pos ++ [k.val + 1])) U (as k) := dropAt3_of cells U ha
          simp only [facW3, QPBXEncFInj.facW, Fin.cases_succ, ih, restrictGuide, hd]
      rw [flF3_word, QPBXEncFInj.flF_word, hfac]
      rfl

/-- **`flF3_eq`**: at the root. -/
theorem flF3_eq (cells : Cells L) (U : Finset ℤ) (g : Gd) (τ : LEx L) (q : ℤ) (r : ℤ → Bool) :
    flF3 cells plusAt val keep U g τ [] q r = flF plusAt val keep U (restrictGuide cells U τ g) τ [] q r :=
  flF3_eq_sub plusAt val keep cells U g τ τ [] q r (atP_nil τ)

/-- The window of a guide under rule 3 is the window of its restriction under rule 1. -/
theorem costF3_eq (cells : Cells L) (q : ℤ) (τ : LEx L) (g : Gd) :
    costF3 cells plusAt val keep q τ g = costF plusAt val keep q τ (restrictGuide cells (usubF τ) τ g) := by
  unfold costF3 costF
  rw [flF3_eq]

/-- **The rule-3 code is the rule-1 code along a guide** (`QPBXEncFRec.toTermG`). -/
theorem toTermF3_eq_G (cells : Cells L) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    toTermF3 cells plusAt val keep q piv τ =
      QPBXEncFRec.toTermG plusAt val keep q piv τ
        (restrictGuide cells (usubF τ) τ (gOpt3 cells plusAt val keep q τ)) := by
  unfold toTermF3 QPBXEncFRec.toTermG
  rw [flF3_eq]

end Eq

/-! ## 4. WIN-F3 and WORD-F3 -/

section Win
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- **WIN-F3 (proved, every labeled term)**: the window bits of `toTermF3 τ` are `2 · labF3 τ`. -/
theorem win_toTermF3 (cells : Cells L) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map wlen).sum =
      2 * labF3 cells plusAt val keep q τ := by
  have h : ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map wlen).sum =
      QPBXFlow.winF (toTermF3 cells plusAt val keep q piv τ).flow := rfl
  rw [h, toTermF3]
  simp only
  rw [QPBXLab.winF_node, QPBXFlow.winL_append, QPBXLab.winL_revL, flF3_eq, winL_flF_eq, ← flF3_eq,
    ← costF3_gOpt3, costF3]
  ring

/-- **WIN-F3, guide form.** -/
theorem win_toTermF3_le (cells : Cells L) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) (g : Gd) :
    ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map wlen).sum ≤
      2 * costF3 cells plusAt val keep q τ g := by
  rw [win_toTermF3]
  exact Nat.mul_le_mul_left 2 (labF3_le_costF3 cells plusAt val keep q τ g)

/-- **WORD-F3 (proved)**: the rule-3 codes are word-only. -/
theorem wordFlow_toTermF3 (cells : Cells L) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    QPBXW3.WordFlow (toTermF3 cells plusAt val keep q piv τ).flow := by
  rw [toTermF3_eq_G]
  unfold QPBXEncFRec.toTermG
  refine QPBXW3.WordFlow.node _ _ _ ?_
  have h := flF_w plusAt val keep (usubF τ) (restrictGuide cells (usubF τ) τ (gOpt3 cells plusAt val keep q τ)) τ [] q
    fun _ => false
  exact allW_append h.1 (QPBXLab.wf_revL _ h.2)

end Win

end QPCodex.CellRule
