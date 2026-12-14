import imbrie.QREBRotC
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFInjDec
import imbrie.QPCodexCellRule
import imbrie.QPBXEncG
import imbrie.QREBRot
import imbrie.QREBAnc

/-! # QREBRotCBr · W1-M: `flF3C` is `flPC portsG (reachC ..)` along the restricted guide -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPT2Cat QPBXT
open QPBXEncF hiding bitsF
open QPBXEncFInj QPCodex.CellRule QPBXEncG

namespace QREBRotC
open QREBRot QREBAnc

variable {L : ℕ}

/-- The reach parameter of the restricted contact order. -/
def rfC (cells : Cells L) (U : Finset ℤ) : List ℕ → LEx L → Finset ℤ := fun p a => reachC cells U a p

/-- The sites a node drops at a position of a shadow (copy of the private `dropAt3`). -/
def dropAtC (cells : Cells L) (U : Finset ℤ) (τ : LEx L) (p : List ℕ) : Finset ℤ :=
  ((atP τ p).map (dropped (cells p) U)).getD ∅

theorem dropAtC_of (cells : Cells L) (U : Finset ℤ) {τ a : LEx L} {p : List ℕ}
    (h : atP τ p = some a) : dropAtC cells U τ p = dropped (cells p) U a := by
  simp [dropAtC, h]

theorem rg_chI (cells : Cells L) (U : Finset ℤ) (τ : LEx L) (g : Gd) (p : List ℕ) :
    (restrictGuide cells U τ g).chI p = g.chI p \ dropAtC cells U τ p := rfl
theorem rg_chO (cells : Cells L) (U : Finset ℤ) (τ : LEx L) (g : Gd) (p : List ℕ) :
    (restrictGuide cells U τ g).chO p = g.chO p \ dropAtC cells U τ p := rfl
theorem rg_ori (cells : Cells L) (U : Finset ℤ) (τ : LEx L) (g : Gd) (p : List ℕ) :
    (restrictGuide cells U τ g).ori p = g.ori p := rfl
theorem restrict_chargeC (T : Op L) (N : Finset (Fin L)) (U R ch : Finset ℤ) :
    (ch \ ((U ∩ ndS T) \ keptSites N R)) ∩ (U ∩ ndS T) = ch ∩ mask T N U R := by
  ext x
  simp only [mask, Finset.mem_inter, Finset.mem_sdiff]
  tauto

section Br
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

theorem flF3C_word (cells : Cells L) (U : Finset ℤ) (g : Gd) (c0 : ℝ) (S0 : Finset (Fin L))
    (z0 z0' : Config L) (a0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    flF3C cells plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO
          (fun j => Fin.cases
            (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
              (tgt S0 z0' (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
            (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
              ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
                (img (S k) ∪ usubF (as k))) c' r'
              (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
            j)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchWC cells U pos S0 a0 S as)) (ancW c S0 a0 S as))
          c r).1,
        hdrF g pos m ++ (QPBXLab.spineO
          (fun j => Fin.cases
            (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
              (tgt S0 z0' (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
            (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
              ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
                (img (S k) ∪ usubF (as k))) c' r'
              (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
            j)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchWC cells U pos S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.1,
        (QPBXLab.spineO
          (fun j => Fin.cases
            (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
              (tgt S0 z0' (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
            (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
              ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
                (img (S k) ∪ usubF (as k))) c' r'
              (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
            j)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchWC cells U pos S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.2) := by
  rw [flF3C]
  rfl

/-- **`flF3C` is `flPC portsG` with the restricted contact, along the restricted guide.** -/
theorem flF3C_eq_sub (cells : Cells L) (U : Finset ℤ) (g : Gd) (τ0 : LEx L) :
    ∀ (a : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool), atP τ0 pos = some a →
      flF3C cells plusAt val keep U g a pos c r =
        flPC portsG (rfC cells U) plusAt val keep U (restrictGuide cells U τ0 g) a pos c r
  | .opq e, pos, c, r, h => by
      have hd : dropAtC cells U τ0 pos = ∅ := by rw [dropAtC_of cells U h]; rfl
      rw [flF3C, flPC]
      simp only [rg_chI, hd, Finset.sdiff_empty]
  | .un k S z z' a, pos, c, r, h => by
      have ha : atP τ0 (pos ++ [0]) = some a := by
        rw [atP_append pos τ0 _ [0] h]; simp only [atP, atP_nil]
      have ih : (fun c' r' => flF3C cells plusAt val keep U g a (pos ++ [0]) c' r') =
          (fun c' r' => flPC portsG (rfC cells U) plusAt val keep U (restrictGuide cells U τ0 g) a
            (pos ++ [0]) c' r') :=
        funext fun c' => funext fun r' => flF3C_eq_sub cells U g τ0 a (pos ++ [0]) c' r' ha
      have hd : dropAtC cells U τ0 pos = dropped (cells pos) U (.un k S z z' a) := dropAtC_of cells U h
      rw [flF3C, flPC, ih]
      cases k with
      | conj T =>
          simp only [unF3, unP, conjP, rg_chI, rg_chO, rg_ori, hd, dropped, restrict_chargeC]
      | pinch => rfl
      | offd => rfl
      | note m => rfl
      | shell σ c0 κ n cs => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r, h => by
      have hfac : (fun j => Fin.cases
            (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
              (tgt S0 z0' (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
            (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
              ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
                (img (S k) ∪ usubF (as k))) c' r'
              (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
              (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
            j : Fin (m + 1) → ℤ → (ℤ → Bool) → QREBRot.Pass) =
          facPC portsG (rfC cells U) plusAt val keep U (restrictGuide cells U τ0 g) pos S0 z0 z0' a0 S z z'
            as := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · have ha : atP τ0 (pos ++ [0]) = some a0 := by
            rw [atP_append pos τ0 _ [0] h]; simp only [atP, atP_nil]
          have ih : (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'') =
              (fun c'' r'' => flPC portsG (rfC cells U) plusAt val keep U (restrictGuide cells U τ0 g)
                a0 (pos ++ [0]) c'' r'') :=
            funext fun c'' => funext fun r'' => flF3C_eq_sub cells U g τ0 a0 (pos ++ [0]) c'' r'' ha
          simp only [facPC, Fin.cases_zero, ih, rg_ori]
        · have ha : atP τ0 (pos ++ [k.val + 1]) = some (as k) := by
            rw [atP_append pos τ0 _ [k.val + 1] h]
            simp [atP, k.isLt]
          have ih : (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'') =
              (fun c'' r'' => flPC portsG (rfC cells U) plusAt val keep U (restrictGuide cells U τ0 g)
                (as k) (pos ++ [k.val + 1]) c'' r'') :=
            funext fun c'' => funext fun r'' =>
              flF3C_eq_sub cells U g τ0 (as k) (pos ++ [k.val + 1]) c'' r'' ha
          have hd : dropAtC cells U τ0 (pos ++ [k.val + 1]) =
              dropped (cells (pos ++ [k.val + 1])) U (as k) := dropAtC_of cells U ha
          simp only [facPC, Fin.cases_succ, ih, rg_chI, rg_ori, hd]
      rw [flF3C_word, flPC_word, hfac]
      rfl

end Br

end QREBRotC
