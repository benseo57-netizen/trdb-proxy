import asyncio, re
from playwright.async_api import async_playwright
URLS={"list":"https://www-old.metal.com/price/Minor-Metals/Tungsten",
      "wo3":"https://www-old.metal.com/Tungsten/202209270001",
      "apt":"https://www-old.metal.com/Tungsten/201308090018"}
async def main():
    async with async_playwright() as p:
        b=await p.chromium.launch(); pg=await b.new_page()
        for k,u in URLS.items():
            await pg.goto(u,wait_until="domcontentloaded",timeout=40000); await pg.wait_for_timeout(4000)
            t=await pg.inner_text("body")
            print("=====",k)
            if k=="list":
                for l in t.splitlines():
                    if re.search(r"Oxide|Paratungstate|APT",l,re.I): print(l)
                i=t.find("Tungsten Oxide"); print(t[i-200:i+600] if i>=0 else t[:1500])
            else:
                i=t.find("VAT excluded"); print(t[i-300:i+900] if i>=0 else t[:2000])
        await b.close()
asyncio.run(main())
