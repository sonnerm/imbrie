import imbrie.QREBRot
import imbrie.QPT2CatCode
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFInjDec

/-! # QREBRotC · W1-M: the gap-chained encoder with a reach parameter

Item W1-M of `QREB_W1_workorder.md`. New files only (`QREBRotC*`).

`flPC pw rf` is `QREBRot.flP pw` with the word contact read from `rf : List ℕ → LEx L → Finset ℤ`
(`rf := fun _ a => reachF U a` is the old contact, `rf := fun p a => reachC cells U a p` is W2's).
This file gives the definition, the word unfolding, and the bridge to the old contact order. The writer interface
and the bridge from `QREBAnc.flF3C` are developed in companion files. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPT2Cat QPBXT
open QPBXEncF hiding bitsF
open QPBXEncFInj

namespace QREBRotC
open QREBRot

variable {L : ℕ}

/-- The word contact read from `rf`. -/
def rchWR (rf : List ℕ → LEx L → Finset ℤ) (pos : List ℕ) (S0 : Finset (Fin L)) (a0 : LEx L)
    {m : ℕ} (S : Fin m → Finset (Fin L)) (as : Fin m → LEx L) : Fin (m + 1) → Finset ℤ := fun j =>
  Fin.cases (img S0 ∪ rf (pos ++ [0]) a0) (fun k => img (S k) ∪ rf (pos ++ [k.val + 1]) (as k)) j

/-- **`flP` with the word contact `rf`.** -/
def flPC (pw : Wr) (rf : List ℕ → LEx L → Finset ℤ) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    LEx L → List ℕ → ℤ → (ℤ → Bool) → QREBRot.Pass
  | .opq e, pos, c, r =>
      let ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e))
      ([portOf c ch], [portOf c ch], flipSet r ch)
  | .un k S z z' a, pos, c, r =>
      unP pw k U (g.chI pos) (g.chO pos) c r fun r0 =>
        slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flPC pw rf plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
      let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → QREBRot.Pass := fun j =>
        Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flPC pw rf plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flPC pw rf plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
          j
      let anc : Fin (m + 1) → ℤ := fun j =>
        Fin.cases
          (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
          (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) j
      let rch : Fin (m + 1) → Finset ℤ := fun j =>
        Fin.cases (img S0 ∪ rf (pos ++ [0]) a0) (fun k => img (S k) ∪ rf (pos ++ [k.val + 1]) (as k)) j
      let e : Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
        decide (j ≠ j') && decide (rch j ∩ rch j').Nonempty &&
          pbF (fun i => g.side (pos ++ [i])) j.val j'.val
      let sp := QPBXLab.spineO fac anc (topoF e anc) c r
      (hdrF g pos m ++ sp.1, hdrF g pos m ++ sp.2.1, sp.2.2)

variable (pw : Wr) (rf : List ℕ → LEx L → Finset ℤ) (plusAt : ℕ → Config L) (val : KRow → ℝ)
  (keep : SInfo L → KRow → Bool)

/-- The factors of a word under the writer `pw`. -/
def facPC (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) : Fin (m + 1) → ℤ → (ℤ → Bool) → QREBRot.Pass :=
  fun j =>
    Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flPC pw rf plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flPC pw rf plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
      j

theorem flPC_word (U : Finset ℤ) (g : Gd) (c0 : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    flPC pw rf plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO (facPC pw rf plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchWR rf pos S0 a0 S as)) (ancW c S0 a0 S as))
          c r).1,
        hdrF g pos m ++ (QPBXLab.spineO (facPC pw rf plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchWR rf pos S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.1,
        (QPBXLab.spineO (facPC pw rf plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchWR rf pos S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.2) := by
  rw [flPC]
  rfl

/-- The old contact (`reachF`) is the old encoder `flP`. -/
theorem flPC_reachF (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      flPC pw (fun _ a => reachF U a) plusAt val keep U g τ pos c r = flP pw plusAt val keep U g τ pos c r
  | .opq e, pos, c, r => by rw [flPC, flP]
  | .un k S z z' a, pos, c, r => by
      have ih : (fun c' r' => flPC pw (fun _ a => reachF U a) plusAt val keep U g a (pos ++ [0]) c' r') =
          (fun c' r' => flP pw plusAt val keep U g a (pos ++ [0]) c' r') :=
        funext fun c' => funext fun r' => flPC_reachF U g a (pos ++ [0]) c' r'
      rw [flPC, flP, ih]
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      have hfac : facPC pw (fun _ a => reachF U a) plusAt val keep U g pos S0 z0 z0' a0 S z z' as =
          facP pw plusAt val keep U g pos S0 z0 z0' a0 S z z' as := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · have ih : (fun c'' r'' => flPC pw (fun _ a => reachF U a) plusAt val keep U g a0 (pos ++ [0]) c'' r'') =
              (fun c'' r'' => flP pw plusAt val keep U g a0 (pos ++ [0]) c'' r'') :=
            funext fun c'' => funext fun r'' => flPC_reachF U g a0 (pos ++ [0]) c'' r''
          simp only [facPC, facP, Fin.cases_zero, ih]
        · have ih : (fun c'' r'' => flPC pw (fun _ a => reachF U a) plusAt val keep U g (as k)
              (pos ++ [k.val + 1]) c'' r'') =
              (fun c'' r'' => flP pw plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'') :=
            funext fun c'' => funext fun r'' => flPC_reachF U g (as k) (pos ++ [k.val + 1]) c'' r''
          simp only [facPC, facP, Fin.cases_succ, ih]
      rw [flPC_word, flP_word, hfac]
      rfl

end QREBRotC
