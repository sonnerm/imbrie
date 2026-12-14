import imbrie.QAEncoderFlatCell
import imbrie.QAEncoderAnchorRate
import imbrie.QAEncoderDigitLayout
import imbrie.QAEncoderReserve

/-! # A common allowance for all displacement fields

Each word charges the anchor sweep. Each shell additionally charges
18 times its local logarithmic diameter. Each rotation charges one
initial displacement. There are six inherited anchor displacements
and one inherited rotation displacement per pass. The established
shell rate, multiplied by four, absorbs all of these charges.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Flat.Meter
variable {L m : ℕ}

structure Frame (L : ℕ) where
  orig : QPBXTC.CLEx L
  clk : QPCodex.CellRule.Clocks
  sd : List ℕ → Bool
  cut : QPBXM.Note L → Bool
  N : ℕ → Finset (Fin L)

def Frame.root (f : Frame L) := (slim f.orig).toL
def Frame.U (f : Frame L) := QPBXEncF.usubF f.root
def Frame.cells (f : Frame L) := Flat.cells f.orig

def Frame.reach (f : Frame L) (a : QPBXTC.CLEx L) (p : Launch.Path) := QREBAnc.reachC f.cells f.U a.toL p
def Frame.cost (f : Frame L) (a : QPBXTC.CLEx L) (p : Launch.Path) (c : ℤ) :=
  QREBAnc.ancG (fun r b => QREBAnc.reachC f.cells f.U b r) f.sd a.toL p c

def heads (f : Frame L) : QPBXT.LEx L → List ℕ → ℤ → ℕ
  | .opq _, _, _ => 0
  | .un k S _ _ a, p, c =>
    (match k with
     | .conj T => Digits.size (insert c (QPCodex.CellRule.mask T (f.cells p) f.U (QPBXT.img S ∪ QPBXEncF.reachF f.U a)))
     | _ => 0) + heads f a (p ++ [0]) (QPCodex.ShellAddress.entry (QPBXT.img S) c)
  | .word _ S₀ _ _ a _ S _ _ as, p, c =>
    let A := QPBXEncFInj.ancW c S₀ a S as
    heads f a (p ++ [0]) (QPCodex.ShellAddress.entry (QPBXT.img S₀) (A 0)) + ∑ i,
      heads f (as i) (p ++ [i.val+1]) (QPCodex.ShellAddress.entry (QPBXT.img (S i)) (A i.succ))

def Frame.fee (f : Frame L) (a : QPBXTC.CLEx L) (p : Launch.Path) (c : ℤ) :=
  f.cost a p c + heads f a.toL p c + 18 * Digits.digits f.U a

structure Live (f : Frame L) (a : QPBXTC.CLEx L) (p : Launch.Path) : Prop where
  slots : Thread.Slots a
  atPath : Launch.atC f.orig p = some a

def Bound (f : Frame L) (d : ℕ) (e : QPBXTC.CEx L) (b : ℝ) :=
  0 ≤ b ∧ ∀ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) e, ∀ p, Live f a p →
    ∀ (H : Finset ℤ) (c : ℤ), f.reach (slim a) p ⊆ H → c ∈ H →
      (f.fee (slim a) p c : ℝ) ≤ b + d * Digits.size H

def Gen (f : Frame L) (k : ℕ) (e : QPBXTC.CEx L) (b : ℝ) :=
  0 ≤ b ∧ ∀ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) e, ∀ p, Live f a p → ∀ c,
    Digits.start (slim a) c ∈ QPBXEncF.usubF (slim a).toL ∧
    (f.fee (slim a) p (Digits.start (slim a) c) : ℝ) +
      (4 * (k+6) + 8 * QPBXFlow.hullLen (f.reach (slim a) p) / Anchors.unit k) ≤ b

def rate (k : ℕ) := 4 * Anchors.rate k
def middle (k : ℕ) := 4 * Anchors.middle k

theorem rate_nonneg (k : ℕ) : 0 ≤ rate k := mul_nonneg (by norm_num) (Anchors.rate_nonneg _)
theorem rate_mid (k : ℕ) : rate k ≤ middle k :=
  mul_le_mul_of_nonneg_left (Anchors.rate_mid k) (by norm_num)
theorem monotone_step (k : ℕ) : rate k ≤ rate (k+1) :=
  mul_le_mul_of_nonneg_left (Anchors.monotone_step k) (by norm_num)
theorem middle_next (k : ℕ) : middle k + 1314 / Anchors.unit k ≤ rate (k+1) := by
  unfold middle rate
  linarith only [Anchors.middle_next k,div_nonneg (by norm_num : (0:ℝ) ≤ 1314) (Anchors.unit_pos k).le]

theorem local_reach (C : QPCodex.CellRule.Cells L) (U : Finset ℤ) :
    ∀ (a : QPBXT.LEx L) (p : Launch.Path), QR3P.loc U a ⊆ QREBAnc.reachC C U a p
  | .opq _, _ => Subset.rfl
  | .un _ _ _ _ a, _ =>
    (union_subset_union Subset.rfl (local_reach C U a _)).trans subset_union_left
  | .word _ _ _ _ a _ _ _ _ as, _ => by
    rw [QR3P.loc,QREBAnc.reachC]
    refine union_subset_union (union_subset_union Subset.rfl (local_reach C U a _)) ?_
    refine biUnion_subset.mpr fun i hi => ?_
    refine Subset.trans ?_ (subset_biUnion_of_mem _ hi)
    exact union_subset_union Subset.rfl (local_reach C U (as i) _)

variable {f : Frame L} {d : ℕ} {e : QPBXTC.CEx L} {b : ℝ}

theorem start_in {H : Finset ℤ} {a : QPBXTC.CLEx L} {p : Launch.Path} {c : ℤ}
    (hs : f.reach a p ⊆ H) (hc : c ∈ H) : Digits.start a c ∈ H :=
  Digits.start_mem ((local_reach _ _ _ _).trans hs) hc

theorem Bound.mono {d' : ℕ} {b' : ℝ} (h : Bound f d e b)
    (hd : d ≤ d') (hb : b ≤ b') : Bound f d' e b' := by
  refine ⟨h.1.trans hb,?_⟩
  intro a ha p hp H c hs hc
  refine (h.2 a ha p hp H c hs hc).trans ?_
  gcongr

theorem Live.unary {r : QPBXT.UKind L} {S z z'} {a : QPBXTC.CLEx L} {p : Launch.Path}
    (h : Live f (.un r S z z' a) p) : Live f a (p ++ [0]) := by
  refine ⟨h.slots.2,?_⟩
  rw [Launch.atC_append p _ _ h.atPath,Launch.atC,Launch.atC_nil]

theorem Bound.hidden (hb : 0 ≤ b)
    (he : QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) e = [.opq e]) : Bound f d e b := by
  refine ⟨hb,?_⟩
  intro a ha p _ H c _ _
  obtain rfl := List.mem_singleton.mp (he ▸ ha : a ∈ [QPBXTC.CLEx.opq e])
  exact (Nat.cast_zero (R := ℝ)).le.trans (add_nonneg hb (by positivity))

theorem Bound.unary {e' : QPBXTC.CEx L} (h : Bound f d e b)
    (he : ∀ τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) e', ∃ r S z z' a,
      (∀ T, r ≠ .conj T) ∧ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) e ∧ τ = .un r S z z' a) :
    Bound f d e' b := by
  refine ⟨h.1,?_⟩
  intro τ hτ p hp H c hs hc
  obtain ⟨r,S,z,z',a,hr,ha,rfl⟩ := he _ hτ
  rcases cases_node r S z z' a with hx | ⟨_,_,_,hx⟩
  · rw [hx] at hs ⊢
    have hi := h.2 a ha _ hp.unary H c (subset_union_right.trans (subset_union_left.trans hs)) hc
    cases r <;> first | exact (hr _ rfl).elim |
      simpa only [Frame.fee,Frame.cost,QPBXTC.CLEx.toL,QREBAnc.ancG,heads,Digits.digits,hp.slots.1,
        QPBXBitsGeo.img_empty,Digits.blank,Nat.zero_add] using hi
  · rw [hx]
    exact (Nat.cast_zero (R := ℝ)).le.trans (add_nonneg h.1 (by positivity))

theorem Bound.rotate {V : Op L} (h : Bound f d e b) : Bound f (d+1) (.conj V e) b := by
  refine ⟨h.1,?_⟩
  intro τ hτ p hp H c hs hc
  obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
  have hi := h.2 a ha _ hp.unary H c (subset_union_right.trans (subset_union_left.trans hs)) hc
  have hw : insert c (QPCodex.CellRule.mask V (f.cells p) f.U (QPBXT.img (∅ : Finset (Fin L)) ∪ QPBXEncF.reachF f.U (slim a).toL)) ⊆ H :=
    insert_subset hc (subset_union_right.trans hs)
  have hh := QPBX.nbits_mono (Reserve.hull_mono hw)
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh
  change (Digits.size _ : ℝ) ≤ Digits.size H at hh'
  simp only [Frame.fee,Frame.cost,slim,node,QPBXTC.CLEx.toL,heads,QREBAnc.ancG,Digits.digits,
    QPBXTC.stdPlanC,QPBXBitsGeo.img_empty,Digits.blank,Nat.cast_add,Nat.cast_one] at hh' hi ⊢
  linarith only [hi,hh']

end QAEncoder.Flat.Meter
