Ancillary files for the paper

    "Kahn's conjecture on independent sets of a fixed size in regular graphs"
    by Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

The ancillary material is a formal proof of the results in Lean 4 with Mathlib.

FILES

  README.md
      The statements proved, the layout of the development, the list of axioms used, the
      differences from the proofs in the paper, and the build instructions.

  Kahn.lean, Kahn/, lakefile.toml, lean-toolchain, lake-manifest.json
      The Lean development.

      Kahn/Coeff.lean    the coefficientwise order and the rule of integration (2.1)
      Kahn/Poly.lean     the polynomials A, B, J, the slopes W and the residual polynomial P
                         (Section 2); Lemmas 3.1, 3.2 and 3.4
      Kahn/LemmaJ.lean   Lemma 3.3 and Proposition 4.1
      Kahn/Graph.lean    Lemma 2.1 and the induction of Section 5
      Kahn/Block.lean    the independence polynomial of r K_{d,d}; Theorem 1.1
                         (kahn_conjecture), the inequality of Theorem 1.2
                         (indepCount_le_of_edges) and Corollary 1.3
                         (indepCount_le_of_regular)

HOW TO REPRODUCE

  Install elan (the Lean toolchain manager); git is also needed.  Then, in the directory
  that contains lakefile.toml:

  lake exe cache get && lake build
      Checks the formal proof.  A few minutes after the compiled Mathlib has been downloaded.

  To list the axioms, put the following lines in a file Axioms.lean and run
  "lake env lean Axioms.lean":

      import Kahn
      #print axioms Kahn.kahn_conjecture
      #print axioms Kahn.indepCount_le_of_edges
      #print axioms Kahn.indepCount_le_of_regular

  Each line of the output must list exactly propext, Classical.choice and Quot.sound.
