# Sources

The finite checks use the C++ and Python standard libraries. The formal directory is licensed under Apache 2.0 and uses [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) at the revisions specified by its toolchain and Lake manifest. The build downloads these dependencies separately. The formal verification scripts adapt Javi Lopez's [isosceles project](https://github.com/Javilop/erdos-503-isosceles/tree/032defe7a59eaf7b2c864ed7ee9c8a00eb49ba96/formal).

The [article](paper.pdf) gives mathematical sources and attribution. They include the formulation by Erdős and Sauer, the covering question of Aharoni and Zerbib, the private replacements of C. Davis and contributors, Hall's marriage theorem, and Javi Lopez's [one-insertion argument](https://github.com/Javilop/erdos-719-two-replacements/tree/01b4d012cbb1bac2886cdc617f5d31caaa56d991). Some supporting routines for matching, covers and tests adapt the author's MIT-licensed [single-replacement code](https://github.com/Javilop/erdos-719-single-replacements/tree/0036b532dcb2099fd13c1a1fcabe9ea4d73e7dfc/checks).

The article uses TeX Gyre Pagella text and math fonts. The source can be typeset with Tectonic. The generated PDF is included.
