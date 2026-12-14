import imbrie.I1RPCell
import imbrie.I1QWord

/-! # I1RPWordT · words over local seeds and local shells, across two partitions (stage P-2, tool)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

Every word family of the pass is an `I1QWord.WordT S A K tb` (a seed, `m ≥ 1` shells, the bracket rule `RetG`
against the seed's base `K s` with shell bookings `tb`). A word lies in a set of sites iff its seed and every one
of its shells do. This file proves, once:

* `retG_phys`, `retG_transfer`: the bracket rule read through sites (a booking shares a cell with another iff
  their sites meet), hence carried between two **different** partitions by maps that keep bookings as sets of
  sites (`I1QWord.WordT.congr` needs equal cell sets on one partition);
* **`locCongr`**: words whose seed satisfies `pS` and all of whose shells satisfy `pA`, carried by equivalences
  of the local seeds and of the local shells that keep bases and bookings as sites: the same length, grade,
  weight and booking as sites (`locCongr_grade`, `locCongr_weight`, `locCongr_book`), the seed and every shell
  being carried by the given equivalences. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPWordT

open PX I1QWord I1RPCell
open Finset

variable {L : ℕ}

/-! ## The bracket rule in sites -/

theorem retG_phys (Pt : Partition L) {A : Type} (tb : A → Finset (Fin Pt.n)) (K : Finset (Fin Pt.n))
    {m : ℕ} (w : Fin m → A) :
    RetG tb K w ↔ ∀ i : Fin m, (Pt.phys (tb (w i)) ∩
      (Pt.phys K ∪ (univ.filter fun j : Fin m => j < i).biUnion fun j => Pt.phys (tb (w j)))).Nonempty := by
  unfold RetG
  apply forall_congr'
  intro i
  rw [inter_nonempty_iff Pt, Pt.phys_union, phys_biUnion]

theorem retG_transfer {Pt Pt' : Partition L} {A A' : Type} {tb : A → Finset (Fin Pt.n)}
    {tb' : A' → Finset (Fin Pt'.n)} {K : Finset (Fin Pt.n)} {K' : Finset (Fin Pt'.n)}
    (hK : Pt'.phys K' = Pt.phys K) {m : ℕ} (w : Fin m → A) (w' : Fin m → A')
    (htb : ∀ i, Pt'.phys (tb' (w' i)) = Pt.phys (tb (w i))) :
    RetG tb' K' w' ↔ RetG tb K w := by
  rw [retG_phys Pt', retG_phys Pt, hK]
  simp only [htb]

/-! ## Local words, carried across two partitions -/

section LocCongr
variable {Pt Pt' : Partition L} {S S' A A' : Type} {Kf : S → Finset (Fin Pt.n)}
  {Kf' : S' → Finset (Fin Pt'.n)} {tb : A → Finset (Fin Pt.n)} {tb' : A' → Finset (Fin Pt'.n)}
  {pS : S → Prop} {pS' : S' → Prop} {pA : A → Prop} {pA' : A' → Prop}

/-- **Local words of one state correspond to local words of the other.** -/
def locCongr (eS : {s // pS s} ≃ {s' // pS' s'}) (eA : {a // pA a} ≃ {a' // pA' a'})
    (hK : ∀ s, Pt'.phys (Kf' (eS s).1) = Pt.phys (Kf s.1))
    (htb : ∀ a, Pt'.phys (tb' (eA a).1) = Pt.phys (tb a.1)) :
    {w : WordT S A Kf tb // pS w.2.1.1 ∧ ∀ i, pA (w.2.1.2 i)} ≃
      {w' : WordT S' A' Kf' tb' // pS' w'.2.1.1 ∧ ∀ i, pA' (w'.2.1.2 i)} where
  toFun w := ⟨⟨w.1.1, ⟨((eS ⟨w.1.2.1.1, w.2.1⟩).1, fun i => (eA ⟨w.1.2.1.2 i, w.2.2 i⟩).1), w.1.2.2.1,
      (retG_transfer (hK ⟨w.1.2.1.1, w.2.1⟩) w.1.2.1.2 (fun i => (eA ⟨w.1.2.1.2 i, w.2.2 i⟩).1)
        (fun i => htb ⟨w.1.2.1.2 i, w.2.2 i⟩)).2 w.1.2.2.2⟩⟩,
    (eS ⟨w.1.2.1.1, w.2.1⟩).2, fun i => (eA ⟨w.1.2.1.2 i, w.2.2 i⟩).2⟩
  invFun w := ⟨⟨w.1.1, ⟨((eS.symm ⟨w.1.2.1.1, w.2.1⟩).1, fun i => (eA.symm ⟨w.1.2.1.2 i, w.2.2 i⟩).1),
      w.1.2.2.1,
      (retG_transfer (tb := tb) (tb' := tb') (K := Kf (eS.symm ⟨w.1.2.1.1, w.2.1⟩).1) (K' := Kf' w.1.2.1.1)
        (by rw [← hK, Equiv.apply_symm_apply]) (fun i => (eA.symm ⟨w.1.2.1.2 i, w.2.2 i⟩).1) w.1.2.1.2
        (fun i => by rw [← htb, Equiv.apply_symm_apply])).1 w.1.2.2.2⟩⟩,
    (eS.symm ⟨w.1.2.1.1, w.2.1⟩).2, fun i => (eA.symm ⟨w.1.2.1.2 i, w.2.2 i⟩).2⟩
  left_inv := by
    rintro ⟨⟨m, ⟨⟨s, f⟩, hm, hret⟩⟩, hs, hf⟩
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))))
    · exact congrArg Subtype.val (eS.symm_apply_apply ⟨s, hs⟩)
    · exact congrArg Subtype.val (eA.symm_apply_apply ⟨f i, hf i⟩)
  right_inv := by
    rintro ⟨⟨m, ⟨⟨s, f⟩, hm, hret⟩⟩, hs, hf⟩
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))))
    · exact congrArg Subtype.val (eS.apply_symm_apply ⟨s, hs⟩)
    · exact congrArg Subtype.val (eA.apply_symm_apply ⟨f i, hf i⟩)

variable (eS : {s // pS s} ≃ {s' // pS' s'}) (eA : {a // pA a} ≃ {a' // pA' a'})
  (hK : ∀ s, Pt'.phys (Kf' (eS s).1) = Pt.phys (Kf s.1))
  (htb : ∀ a, Pt'.phys (tb' (eA a).1) = Pt.phys (tb a.1))

theorem locCongr_grade {sg : S → ℕ} {sg' : S' → ℕ} {tg : A → ℕ} {tg' : A' → ℕ}
    (hsg : ∀ s, sg' (eS s).1 = sg s.1) (htg : ∀ a, tg' (eA a).1 = tg a.1)
    (w : {w : WordT S A Kf tb // pS w.2.1.1 ∧ ∀ i, pA (w.2.1.2 i)}) :
    WordT.grade sg' tg' (locCongr eS eA hK htb w).1 = WordT.grade sg tg w.1 := by
  show sg' (eS ⟨w.1.2.1.1, w.2.1⟩).1 + ∑ i, tg' (eA ⟨w.1.2.1.2 i, w.2.2 i⟩).1 =
    sg w.1.2.1.1 + ∑ i, tg (w.1.2.1.2 i)
  rw [hsg]
  simp only [htg]

theorem locCongr_weight {sw : S → ℝ} {sw' : S' → ℝ} {tw : A → ℝ} {tw' : A' → ℝ}
    (hsw : ∀ s, sw' (eS s).1 = sw s.1) (htw : ∀ a, tw' (eA a).1 = tw a.1)
    (w : {w : WordT S A Kf tb // pS w.2.1.1 ∧ ∀ i, pA (w.2.1.2 i)}) :
    WordT.weight sw' tw' (locCongr eS eA hK htb w).1 = WordT.weight sw tw w.1 := by
  show (2 ^ w.1.1 / w.1.1.factorial : ℝ) * sw' (eS ⟨w.1.2.1.1, w.2.1⟩).1 *
      ∏ i, tw' (eA ⟨w.1.2.1.2 i, w.2.2 i⟩).1 =
    (2 ^ w.1.1 / w.1.1.factorial : ℝ) * sw w.1.2.1.1 * ∏ i, tw (w.1.2.1.2 i)
  rw [hsw]
  simp only [htw]

theorem locCongr_book (w : {w : WordT S A Kf tb // pS w.2.1.1 ∧ ∀ i, pA (w.2.1.2 i)}) :
    Pt'.phys (WordT.book (locCongr eS eA hK htb w).1) = Pt.phys (WordT.book w.1) := by
  show Pt'.phys (Kf' (eS ⟨w.1.2.1.1, w.2.1⟩).1 ∪
      univ.biUnion fun i => tb' (eA ⟨w.1.2.1.2 i, w.2.2 i⟩).1) =
    Pt.phys (Kf w.1.2.1.1 ∪ univ.biUnion fun i => tb (w.1.2.1.2 i))
  rw [Pt'.phys_union, Pt.phys_union, phys_biUnion, phys_biUnion, hK]
  simp only [htb]

end LocCongr

end I1RPWordT
