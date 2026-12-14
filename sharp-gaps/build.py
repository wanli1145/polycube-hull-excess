"""Run with Tectonic, pypdf and reportlab in an up-to-date TeX installation."""
from pathlib import Path
import io, tempfile, subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
base=Path(__file__).resolve().parent
titles=["Sharp positive gaps", "Asymmetric layers", "Extremizers", "Mixed products", "Section errors", "Regular local rings", "Scalar equality", "Examples and scope"]
out=base/"pdf"/"results.pdf"
out.parent.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory() as d:
    subprocess.run(["tectonic","--untrusted","--only-cached","--keep-logs",
                    "--outdir",d,str(base/"results.tex")],check=True)
    log=(Path(d)/"results.log").read_text(errors="replace")
    assert "Overfull" not in log and "Missing character" not in log
    src=PdfReader(Path(d)/"results.pdf")
    assert len(src.pages)==len(titles)
    report=PdfWriter()
    for i,(page,topic) in enumerate(zip(src.pages,titles),1):
        buf=io.BytesIO()
        c=Canvas(buf,pagesize=(612,792),invariant=1)
        c.setFillColor(HexColor("#00675E"))
        c.setFont("Helvetica-Bold",8.6)
        c.drawString(68,752,"CORNER CUTS     /     PREPRINT  0.3.0")
        c.setFillColor(HexColor("#3A566D"))
        c.drawRightString(544,752,topic.upper())
        c.setStrokeColor(HexColor("#A1BEB8"))
        c.setLineWidth(.55)
        c.line(68,742,544,742)
        c.line(68,50,544,50)
        c.setFont("Helvetica",8.5)
        c.drawString(68,34,"15 DECEMBER 2026      /      WORKING DRAFT FOR INDEPENDENT REVIEW")
        c.setFont("Helvetica-Bold",8.5)
        c.drawRightString(544,34,f"{i:02d}     /     {len(titles):02d}")
        c.showPage()
        c.save()
        page.merge_page(PdfReader(io.BytesIO(buf.getvalue())).pages[0])
        report.add_page(page)
        report.add_outline_item(topic,i-1)
    report.add_metadata({"/Title":"Sharp gaps for monomial ideals and bounds for products in regular local rings",
                         "/Subject":"Sharp finite gaps, mixed products and a scalar comparison"})
    report.write(out)
r=PdfReader(out)
links=[a.get_object()["/A"]["/URI"] for p in r.pages for a in p.get("/Annots",[]) if "/A" in a.get_object() and "/URI" in a.get_object()["/A"]]
assert len(links)>=6 and all(u.startswith('https://') for u in links)
print(len(r.pages), "pages,",len(links),"source links.")
for u in dict.fromkeys(links):print(u)
