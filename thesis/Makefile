OTT_OPTS = -colour false -tex_show_meta false -tex_wrap false -merge true
OTT_FILTER_OPTS = -merge true
SRC = Code/type-inference/src
PDFLATEX = pdflatex -halt-on-error

chapters := introduction.lhs \
		milner.lhs \
		units.lhs \
		miller.lhs \
		inch.lhs \
		evidence.lhs \
		elaboration.lhs \
		applications.lhs \
		conclusion.lhs \
		appendix-milner.lhs \
		appendix-units.lhs \
		appendix-miller.lhs \
		appendix-proofs.lhs

otts := milner.ott \
		units.ott \
		miller.ott \
		inch.ott

thesis: thesis.pdf

chapters: $(chapters:.lhs=.chapter.pdf)

systems: $(otts:.ott=.system.pdf)

quick: thesis.tex thesis.bib mylhs2TeX.sty $(chapters:.lhs=.tex) amgthesis.cls adam-macros.tex conor-macros.tex $(otts:.ott=.ott.tex) acks.tex epigraph.tex abstract.tex colophon.tex
	$(PDFLATEX) thesis

clean:
	-rm *.aux *.bbl *.blg *.idx *.ilg *.ind *.lof *.log *.lot *.out *.toc *.ptb *.ott.tex *.ottsys *.lhs.filtered thesis.pdf *.chapter.pdf *.system.pdf $(SRC)/PatternUnify/Check.lhs.filtered $(SRC)/PatternUnify/Unify.lhs.filtered

bibclean:
	-rm *.aux *.bbl *.blg *.ptb 

.PHONY: thesis chapters systems quick clean


thesis.pdf: thesis.tex thesis.bib mylhs2TeX.sty $(chapters:.lhs=.tex) amgthesis.cls adam-macros.tex conor-macros.tex $(otts:.ott=.ott.tex) acks.tex epigraph.tex abstract.tex colophon.tex
	$(PDFLATEX) thesis
	bibtex thesis
	makeindex thesis	
	$(PDFLATEX) thesis
	$(PDFLATEX) thesis

%.system.pdf: %.tex %.system.tex %.ott.tex
	$(PDFLATEX) $*.system

%.chapter.pdf: %.tex %.chapter.tex amgthesis.cls adam-macros.tex thesis.bib thesis.tex
	$(PDFLATEX) $*.chapter
	bibtex $*.chapter
	$(PDFLATEX) $*.chapter
	$(PDFLATEX) $*.chapter

milner.chapter.pdf: milner.ott.tex
units.chapter.pdf: units.ott.tex milner.ott.tex
miller.chapter.pdf: miller.ott.tex
inch.chapter.pdf: inch.ott.tex
evidence.chapter.pdf: inch.ott.tex
elaboration.chapter.pdf: inch.ott.tex




%.tex : %.lhs.filtered mylhs2TeX.sty
	lhs2TeX --poly -l thesis=True -o $@ $<

%.sty : %.lhs
	lhs2TeX --poly -o $@ $<

%.ott.tex : %.ottsys
	time ott $(OTT_OPTS) -tex_name_prefix $* -readsys $< -o $@

%.ottsys : %.ott common.ott
	time ott $(OTT_OPTS) -tex_name_prefix $* -i common.ott -i $< -writesys $*.ottsys


appendix-milner.tex: $(SRC)/Milner/Type.lhs $(SRC)/Milner/Unify.lhs $(SRC)/Milner/Infer.lhs $(SRC)/Milner/Zipper.lhs

appendix-units.tex: $(SRC)/Units/Group.lhs $(SRC)/Units/Type.lhs $(SRC)/Units/GroupUnify.lhs $(SRC)/Units/Unify.lhs

appendix-miller.tex: $(SRC)/PatternUnify/Tm.lhs $(SRC)/PatternUnify/Context.lhs $(SRC)/PatternUnify/Check.lhs.filtered $(SRC)/PatternUnify/Unify.lhs.filtered

appendix-proofs.tex: appendix-proofs-milner.tex appendix-proofs-units.tex appendix-proofs-miller.tex appendix-proofs-evidence.tex

introduction.lhs.filtered: introduction.lhs
	cp $< $@

milner.lhs.filtered: milner.lhs milner.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix milner -readsys milner.ottsys -tex_filter $< $@

units.lhs.filtered: units.lhs units.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix units -readsys units.ottsys -tex_filter $< $@

miller.lhs.filtered: miller.lhs miller.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix miller -readsys miller.ottsys -tex_filter $< $@

inch.lhs.filtered: inch.lhs inch.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix inch -readsys inch.ottsys -tex_filter $< $@

evidence.lhs.filtered: evidence.lhs inch.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix inch -readsys inch.ottsys -tex_filter $< $@

elaboration.lhs.filtered: elaboration.lhs inch.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix inch -readsys inch.ottsys -tex_filter $< $@

applications.lhs.filtered: applications.lhs
	cp $< $@

conclusion.lhs.filtered: conclusion.lhs
	cp $< $@

appendix-milner.lhs.filtered: appendix-milner.lhs
	cp $< $@

appendix-units.lhs.filtered: appendix-units.lhs
	cp $< $@

appendix-miller.lhs.filtered: appendix-miller.lhs
	cp $< $@

appendix-proofs.lhs.filtered: appendix-proofs.lhs
	cp $< $@

appendix-proofs-milner.lhs.filtered: appendix-proofs-milner.lhs milner.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix milner -readsys milner.ottsys -tex_filter $< $@

appendix-proofs-units.lhs.filtered: appendix-proofs-units.lhs units.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix units -readsys units.ottsys -tex_filter $< $@

appendix-proofs-miller.lhs.filtered: appendix-proofs-miller.lhs inch.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix miller -readsys miller.ottsys -tex_filter $< $@

appendix-proofs-evidence.lhs.filtered: appendix-proofs-evidence.lhs inch.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix inch -readsys inch.ottsys -tex_filter $< $@

$(SRC)/PatternUnify/Check.lhs.filtered: $(SRC)/PatternUnify/Check.lhs miller.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix miller -readsys miller.ottsys -tex_filter $< $@

$(SRC)/PatternUnify/Unify.lhs.filtered: $(SRC)/PatternUnify/Unify.lhs miller.ottsys
	time ott $(OTT_FILTER_OPTS) -tex_name_prefix miller -readsys miller.ottsys -tex_filter $< $@
