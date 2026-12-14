import imbrie.QAEncoderFlatMeter
import imbrie.QAEncoderAnchorCost

/-! Exact decomposition of the combined price at a word and
the corresponding upper bound at a shell. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Flat.Meter
variable {L m : ℕ} {f : Frame L}

private theorem sweep_shell {σ : QPBXT.SInfo L} {cc κ S z z' a} {nums : Fin m → QPBXTC.NumD L}
    {y y' : Fin m → Config L} {as : Fin m → QPBXTC.CLEx L} (hn : (QPBXT.img S).Nonempty)
    (hm : m ≤ 2) (pos : List ℕ)
    {H : Finset ℤ} {c : ℤ}
    (hs : QPBXT.img S ⊆ H) (hc : c ∈ H) (hk : ∀ i, QR3P.loc f.U (as i).toL ⊆ H) :
    f.cost (.shell σ cc κ S z z' a m nums (fun _ => ∅) y y' as) pos c ≤
      6 * Digits.size H + f.cost a (pos ++ [0,0]) ((QPBXT.img S).min' hn) +
        ∑ i, f.cost (as i) (pos ++ [i.val+1]) (Digits.start (as i) c) := by
  let A : Fin (m+1) → ℤ := Fin.cases ((QPBXT.img S).min' hn) (fun i : Fin m => Digits.start (as i) c)
  have ha (i) : A i ∈ H := by
    cases i using Fin.cases with
    | zero => exact hs (min'_mem _ hn)
    | succ j => exact Digits.start_mem (hk j) hc
  have he (e : Fin (m+1) → Fin (m+1) → Bool) :
      2 * QREBAnc.spineDisp A (QPBXEncF.topoF e A) c ≤ 6 * Digits.size H := by
    have hh := Anchors.small_walk A ha (QPBXEncF.topoF e A) c hc
    rw [(QPBXEncFOps.topoF_perm _ _).length_eq,List.length_finRange] at hh
    have := Nat.mul_le_mul_right (Digits.size H) hm
    rw [Nat.succ_mul] at hh
    omega
  simp only [Frame.cost, QPBXTC.CLEx.toL, QREBAnc.ancG, QPBXEncFInj.ancW, QPBXBitsGeo.img_empty,
    Finset.not_nonempty_empty, ↓reduceDIte, QPBXW3.anch, hn, Option.getD_some, Fin.cases_succ,
    QPCodex.ShellAddress.entry, List.append_assoc, List.cons_append, List.nil_append, Digits.start]
  have hanc : QPBXEncFInj.ancW c (∅ : Finset (Fin L)) (.un (.shell σ cc κ 0 (fun i => i.elim0)) S z z' a.toL)
      (fun _ => ∅) (fun k => (as k).toL) = A := by
    funext i
    simp [QPBXEncFInj.ancW,QPBXBitsGeo.img_empty,QPBXW3.anch,hn,A,Digits.start]
  rw [hanc]
  exact Nat.add_le_add (Nat.add_le_add (he _) le_rfl) le_rfl

private theorem sweep_word (cc : ℝ) (z z' : Config L) (a : QPBXTC.CLEx L) (y y' : Fin m → Config L)
    (as : Fin m → QPBXTC.CLEx L) (pos : List ℕ) (c : ℤ) :
    let A : Fin (m+1) → ℤ := Fin.cases (Digits.start a c) (fun i : Fin m => Digits.start (as i) c)
    let R : Fin (m+1) → Finset ℤ := Fin.cases (f.reach a (pos ++ [0]))
      (fun i : Fin m => f.reach (as i) (pos ++ [i.val+1]))
    let e := QPBXEncFInj.edgeW (fun i => f.sd (pos ++ [i])) R
    f.cost (.word cc ∅ z z' a m (fun _ => ∅) y y' as) pos c =
      2 * QREBAnc.spineDisp A (QPBXEncF.topoF e A) c + f.cost a (pos ++ [0]) (Digits.start a c) +
        ∑ i, f.cost (as i) (pos ++ [i.val+1]) (Digits.start (as i) c) := by
  simp [Frame.cost,Frame.reach,QPBXTC.CLEx.toL,QREBAnc.ancG,QPBXEncFInj.ancW,
    QPBXBitsGeo.img_empty,Digits.start,QPCodex.ShellAddress.entry]
  unfold QPBXEncFInj.ancW
  simp [QPBXBitsGeo.img_empty]

variable {σ : QPBXT.SInfo L} {cc : ℝ} {κ : Config L → Config L → ℝ}
  {nums : Fin m → QPBXTC.NumD L}

theorem carrier_heads (hn : (QPBXT.img σ.S).Nonempty) (z z' : Config L) (a : QPBXTC.CLEx L)
    (y y' : Fin m → Config L) (as : Fin m → QPBXTC.CLEx L) (p : List ℕ) (c : ℤ) :
    heads f (QPBXTC.CLEx.shell σ cc κ σ.S z z' a m nums (fun _ => ∅) y y' as).toL p c =
      heads f a.toL (p ++ [0,0]) ((QPBXT.img σ.S).min' hn) +
      ∑ i, heads f (as i).toL (p ++ [i.val+1]) (Digits.start (as i) c) := by
  simp only [QPBXTC.CLEx.toL,heads,QPBXEncFInj.ancW,QPBXBitsGeo.img_empty,Finset.not_nonempty_empty,
    ↓reduceDIte,QPBXW3.anch,hn,Option.getD_some,Fin.cases_succ,QPCodex.ShellAddress.entry,
    List.append_assoc,List.cons_append,List.nil_append,Nat.zero_add,Digits.start]

theorem carrier (hn : (QPBXT.img σ.S).Nonempty) (hm : m ≤ 2) (z z' : Config L) (a : QPBXTC.CLEx L)
    (y y' : Fin m → Config L) (as : Fin m → QPBXTC.CLEx L) (p : List ℕ) {H : Finset ℤ} {c : ℤ}
    (hs : f.reach (.shell σ cc κ σ.S z z' a m nums (fun _ => ∅) y y' as) p ⊆ H)
    (hc : c ∈ H) :
    f.fee (.shell σ cc κ σ.S z z' a m nums (fun _ => ∅) y y' as) p c ≤
      24 * Digits.size H + f.fee a (p ++ [0,0]) ((QPBXT.img σ.S).min' hn) +
        ∑ i, f.fee (as i) (p ++ [i.val+1]) (Digits.start (as i) c) := by
  let sh := QPBXTC.CLEx.shell σ cc κ σ.S z z' a m nums (fun _ => ∅) y y' as
  have hl : QR3P.loc f.U sh.toL ⊆ H := (local_reach _ _ _ _).trans hs
  have hsub (i : Fin m) : QR3P.loc f.U (as i).toL ⊆ H :=
    subset_union_right.trans ((subset_biUnion_of_mem
      (fun j => QPBXT.img (∅ : Finset (Fin L)) ∪ QR3P.loc f.U (as j).toL) (mem_univ i)).trans
      (subset_union_right.trans hl))
  have hh := sweep_shell (f := f) (σ := σ) (cc := cc) (κ := κ) (z := z) (z' := z')
    (a := a) (nums := nums) (y := y) (y' := y') hn hm p
    (subset_union_left.trans (subset_union_right.trans (subset_union_left.trans hl))) hc hsub
  have hd : 18 * QPT2Cat.nbits (QPBXFlow.hullLen (QR3P.loc f.U sh.toL)) ≤ 18 * Digits.size H :=
    Nat.mul_le_mul_left _ (QPBX.nbits_mono (Reserve.hull_mono hl))
  simp only [Frame.fee,Digits.digits,carrier_heads hn,sum_add_distrib,← mul_sum]
  dsimp only [sh] at hd
  omega

theorem ordinary (cc : ℝ) (z z' : Config L) (a : QPBXTC.CLEx L) (y y' : Fin m → Config L)
    (as : Fin m → QPBXTC.CLEx L) (pos : List ℕ) (c : ℤ) :
    let A : Fin (m+1) → ℤ := Fin.cases (Digits.start a c) (fun i : Fin m => Digits.start (as i) c)
    let R : Fin (m+1) → Finset ℤ := Fin.cases (f.reach a (pos ++ [0]))
      (fun i : Fin m => f.reach (as i) (pos ++ [i.val+1]))
    let e := QPBXEncFInj.edgeW (fun i => f.sd (pos ++ [i])) R
    f.fee (.word cc ∅ z z' a m (fun _ => ∅) y y' as) pos c =
      2 * QREBAnc.spineDisp A (QPBXEncF.topoF e A) c + f.fee a (pos ++ [0]) (Digits.start a c) +
        ∑ i, f.fee (as i) (pos ++ [i.val+1]) (Digits.start (as i) c) := by
  have hh : heads f (QPBXTC.CLEx.word cc ∅ z z' a m (fun _ => ∅) y y' as).toL pos c =
      heads f a.toL (pos ++ [0]) (Digits.start a c) +
      ∑ i, heads f (as i).toL (pos ++ [i.val+1]) (Digits.start (as i) c) := by
    simp only [QPBXTC.CLEx.toL,heads,QPBXEncFInj.ancW,QPBXBitsGeo.img_empty,Finset.not_nonempty_empty,
      ↓reduceDIte,Digits.blank,Fin.cases_zero,Fin.cases_succ,Digits.start]
  simp only [Frame.fee,sweep_word,hh,Digits.digits,sum_add_distrib,← mul_sum]
  omega

end QAEncoder.Flat.Meter
